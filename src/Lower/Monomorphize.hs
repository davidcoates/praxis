{-# LANGUAGE DataKinds            #-}
{-# LANGUAGE TemplateHaskell      #-}
{-# LANGUAGE TypeFamilies         #-}
{-# LANGUAGE UndecidableInstances #-}

module Lower.Monomorphize
  ( run
  , Monomorphization(..)
  , normalizeSubst
  ) where

import           Check.Type.Instance (unapplyTypeCon)
import           Check.Type.Solve    (normalize)
import           Check.Type.State    (emptyTypeLocal)
import           Common
import           Introspect
import           Lower.State
import           Praxis
import           Stage
import           Term

import           Data.Map.Strict     (Map)
import qualified Data.Map.Strict     as Map
import           Data.Maybe          (fromJust)
import           Data.Set            (Set)
import qualified Data.Set            as Set

import           Control.Lens        (makeLenses)
import           Control.Monad       (forM, forM_, when)
import           Control.Monad.State (StateT, evalStateT, runStateT)
import           Control.Monad.Trans (lift)
import           Data.List           (partition)


data MonoLocal = MonoLocal
  { _topLevelDecls  :: [Annotated Typed Decl]
  -- ^ Monomorphic declarations emitted at the top level.
  , _localPolyNames :: Set Name
  -- ^ Names of polymorphic functions declared in the current Where scope.
  , _pendingDecls   :: [Annotated Typed DeclTerm]
  -- ^ Monomorphic declarations pending injection into the current Where body.
  }

makeLenses ''MonoLocal

emptyMonoLocal :: MonoLocal
emptyMonoLocal = MonoLocal
  { _topLevelDecls  = []
  , _localPolyNames = Set.empty
  , _pendingDecls   = []
  }

type MonoM = StateT MonoLocal Praxis

type family Monomorphization a where
  Monomorphization Program = Annotated Typed Program
  Monomorphization Exp     = (Annotated Typed Program, Annotated Typed Exp)

run :: IsTerm a => Annotated Typed a -> Praxis (Monomorphization a)
run term = case typeof (view value term) of

  ProgramT -> do
    ((), local) <- runStateT (monomorphizeProgram term) emptyMonoLocal
    let program = unsourced (Program (view topLevelDecls local))
    display "monomorphized program" program `ifFlag` debug
    return program

  ExpT -> do
    (exp, local) <- runStateT (monomorphizeExp term) emptyMonoLocal
    let program = unsourced (Program (view topLevelDecls local))
    display "monomorphized program" program `ifFlag` debug
    display "monomorphized exp" exp `ifFlag` debug
    return (program, exp)

  _ -> error "Lower.Monomorphize.run: unexpected term type"

-- | Apply a substitution over any term.
-- Replaces each TypeVar whose name appears in the substitution with the corresponding concrete type, then
-- normalizes, so that a view substituted on to a Copy type is removed.
applySubst :: IsTerm a => Substitution Typed -> Annotated Typed a -> MonoM (Annotated Typed a)
applySubst subst term = lift $ evalStateT (normalize (sub (embedSub f) term)) emptyTypeLocal
  where
    mapping = [ (n, ty) | (_ :< TypePatVar _ n, ty) <- subst ]
    f :: Annotated Typed Type -> Maybe (Annotated Typed Type)
    f (_ :< TypeVar _ n) = lookup n mapping
    f _                  = Nothing

monomorphize :: forall a. IsTerm a => Annotated Typed a -> MonoM (Annotated Typed a)
monomorphize term = case typeof (view value term) of
  ExpT -> monomorphizeExp term
  PatT -> monomorphizePat term
  _    -> value (recurseTerm monomorphize) term

monomorphizeExp :: Annotated Typed Exp -> MonoM (Annotated Typed Exp)
monomorphizeExp ((src, ty) :< exp) = assertNormalized ty >> ((src, ty) :<) <$> case exp of

  SpecializeVar name subst -> Var <$> specialize name subst

  SpecializeCon name subst -> do
    Just dataName <- lift $ (lowerState . conToDataType) `uses` Map.lookup name
    _ <- specializeDataType dataName subst
    let key = specKey subst
    Just monoConName <- lift $ (lowerState . specializations) `uses` Map.lookup (name, key)
    return (Con monoConName)

  Where body decls -> do
    let (wherePolyDecls, whereMonoDecls) = partition isPolymorphic decls
        newLocalPolyNames = Set.fromList [ name | (_ :< DeclTermVar name _ _) <- wherePolyDecls ]
    saveLift (lowerState . polyDecls) $ saveOver localPolyNames (Set.union newLocalPolyNames) $ saveOver pendingDecls (const []) $ do
      forM_ wherePolyDecls $ \dt -> case view value dt of
        DeclTermVar name _ _ -> lift $ lowerState . polyDecls %= Map.insert name dt
        _                    -> return ()
      whereMonoDecls' <- traverse monomorphize whereMonoDecls
      monoBody <- monomorphizeExp body
      innerPending <- use pendingDecls
      return (Where monoBody (innerPending ++ whereMonoDecls'))

  _ -> recurseTerm monomorphize exp


-- | Throws if the type annotating an expression or pattern is not normalized, i.e. a reference applies to a Copy type.
assertNormalized :: Annotated Typed Type -> MonoM ()
assertNormalized ty = do
  ty' <- lift $ evalStateT (normalize ty) emptyTypeLocal
  when (ty /= ty') $ lift $ throw ("unnormalized type " <> pretty ty <> ", normalizes to " <> pretty ty')

isPolymorphic :: Annotated Typed DeclTerm -> Bool
isPolymorphic (_ :< DeclTermVar _ (Just (_ :< Poly _ _ _)) _) = True
isPolymorphic _                                               = False

-- | Normalize a substitution for use as a deduplication key.
-- Reference labels and view labels only matter to the type checker (lifetime analysis);
-- for code generation all refs are equivalent (non-null pointer), and views are either
-- ref or value. So collapse all TypeRef labels to a canonical one, and treat all
-- concrete ref-flavored views identically.
normalizeSubst :: Substitution Typed -> Substitution Typed
normalizeSubst = map normPair
  where
    canonicalRef = unsourced (TypeRef (mkName "r"))
    normPair (pat, ty) = case view value pat of
      TypePatVar Ref _  -> (pat, canonicalRef)
      TypePatVar View _ -> case view value ty of
        TypeRef _ -> (pat, canonicalRef)
        _         -> (pat, ty)
      _                 -> (pat, ty)

-- | Strip view-application wrappers (TypeApplyOp) from the outermost type.
stripViews :: Annotated s Type -> Annotated s Type
stripViews (_ :< TypeApplyOp _ t) = stripViews t
stripViews t                      = t

-- | The concrete type args identifying a specialization in 'specializations' and 'dataSpecializations'.
specKey :: Substitution Typed -> [Annotated Typed Type]
specKey subst = map snd (normalizeSubst subst)

-- | Look up or create the monomorphic name for a specialization of a user-defined function.
specialize :: Name -> Substitution Typed -> MonoM Name
specialize name subst = do
  let subst' = normalizeSubst subst
  let types = specKey subst
  existing <- lift $ (lowerState . specializations) `uses` Map.lookup (name, types)
  case existing of
    Just monoName -> return monoName
    Nothing -> do
      monoName <- lift $ freshVar name
      -- Register before processing body to handle recursive self-calls
      lift $ lowerState . specializations %= Map.insert (name, types) monoName
      Just polyDecl <- lift $ (lowerState . polyDecls) `uses` Map.lookup name
      localNames <- use localPolyNames
      let isLocal = Set.member name localNames
      monoDecl <- specializeDeclTerm monoName subst' polyDecl
      if isLocal
        then do
          let (_ :< DeclTerm dt) = monoDecl
          pendingDecls %= (++ [dt])
        else
          topLevelDecls %= (++ [monoDecl])
      return monoName

-- | Produce a monomorphic DeclTermVar by substituting the specialization into a polymorphic definition.
specializeDeclTerm :: Name -> Substitution Typed -> Annotated Typed DeclTerm -> MonoM (Annotated Typed Decl)
specializeDeclTerm monoName subst (_ :< DeclTermVar _ qTy bodyExp) = do
  monoTy <- forM qTy $ \qt -> case view value qt of
    Poly _ _ ty -> unsourced . Mono <$> applySubst subst ty
    Mono ty     -> return (unsourced (Mono ty))
  monoBody <- applySubst subst bodyExp >>= monomorphizeExp
  return (unsourced (DeclTerm (unsourced (DeclTermVar monoName monoTy monoBody))))

-- | Look up or create the monomorphic name for a specialization of a polymorphic data type.
specializeDataType :: Name -> Substitution Typed -> MonoM Name
specializeDataType dataName subst = do
  let subst' = normalizeSubst subst
  let types = specKey subst
  existing <- lift $ (lowerState . dataSpecializations) `uses` Map.lookup (dataName, types)
  case existing of
    Just monoDataName -> return monoDataName
    Nothing -> do
      Just polyDecl <- lift $ (lowerState . polyDataDecls) `uses` Map.lookup dataName
      let (_ :< DeclTypeData mode _ typePats cons) = polyDecl

      -- Register mono data type name FIRST (before processing body, handles recursion)
      monoDataName <- lift $ freshVar dataName
      lift $ lowerState . dataSpecializations %= Map.insert (dataName, types) monoDataName

      -- Register a mono name for each constructor
      monoConNames <- forM cons $ \(_ :< DataCon conName _) -> do
        monoConName <- lift $ freshVar conName
        lift $ lowerState . specializations %= Map.insert (conName, types) monoConName
        return monoConName

      -- Apply type-variable substitution to the whole DeclTypeData body
      specData <- applySubst subst' polyDecl

      -- Build a type-rewriting function: TypeApply (TypeCon n) args -> TypeCon monoN
      -- Snapshot taken here, after registering the mono name for this data type, but before
      -- processing nested specializations. This is intentional: rewriteTy only needs to resolve
      -- type constructors referenced in the body of this data type, which must already be
      -- registered (either pre-existing or just added above).
      specializationMap <- lift $ use (lowerState . dataSpecializations)
      let rewriteTy :: Annotated Typed Type -> Maybe (Annotated Typed Type)
          rewriteTy ty = case unapplyTypeCon ty of
            Just (n, args) ->
              let normalizedArgs = map snd (normalizeSubst (zip typePats args))
              in  Map.lookup (n, normalizedArgs) specializationMap <&> \monoName ->
                    unsourced (TypeCon monoName)
            Nothing -> Nothing
          applyRewrites :: IsTerm a => Annotated Typed a -> Annotated Typed a
          applyRewrites = sub (embedSub rewriteTy)

      -- Build the specialized DeclTypeData
      let (_ :< DeclTypeData _ _ _ specCons) = applyRewrites specData
          monoCons = zipWith
            (\((srcCon, _) :< DataCon _ argTy) monoConName ->
              let monoDataTy = unsourced (TypeCon monoDataName)
                  monoConQTy = unsourced (Mono (maybe monoDataTy (\argTy -> unsourced (TypeFn argTy monoDataTy)) argTy))
              in  (srcCon, monoConQTy) :< DataCon monoConName argTy)
            specCons monoConNames
          monoDecl = unsourced (DeclTypeData mode monoDataName [] monoCons)

      topLevelDecls %= (++ [unsourced (DeclType monoDecl)])

      return monoDataName


monomorphizePat :: Annotated Typed Pat -> MonoM (Annotated Typed Pat)
monomorphizePat ((src, ty) :< pat) = assertNormalized ty >> ((src, ty) :<) <$> case pat of
  PatData conName innerPat -> do
    monoConName <- monoConNameFor conName ty
    innerPat'   <- traverse monomorphizePat innerPat
    return (PatData monoConName innerPat')
  _ -> recurseTerm monomorphize pat
  where
    monoConNameFor conName ty = do
      dataName <- lift $ (lowerState . conToDataType) `uses` Map.lookup conName
      case dataName of
        Nothing -> return conName  -- non-polymorphic, keep as-is
        Just dn -> do
          Just (_ :< DeclTypeData _ _ typePats _) <-
            lift $ (lowerState . polyDataDecls) `uses` Map.lookup dn
          case unapplyTypeCon (stripViews ty) of
            Just (_, concreteArgs) -> do
              let subst = zip typePats concreteArgs
              _  <- specializeDataType dn subst
              let key = specKey subst
              monoName <- lift $ (lowerState . specializations) `uses` Map.lookup (conName, key)
              return (fromJust monoName)
            Nothing -> return conName

monomorphizeProgram :: Annotated Typed Program -> MonoM ()
monomorphizeProgram (_ :< Program decls) = do
  lift $ mapM_ collect decls
  mapM_ emitDecl decls
  where
    -- First pass: populate polyDecls/polyDataDecls (pure Praxis state, no output)
    collect :: Annotated Typed Decl -> Praxis ()
    collect (_ :< decl) = case decl of
      DeclTerm dt -> collectDeclTerm dt
      DeclRec ds  -> mapM_ collectDeclRec ds
      DeclType dt -> collectDeclType dt
      _           -> return ()

    collectDeclRec :: Annotated Typed DeclRec -> Praxis ()
    collectDeclRec (_ :< DeclRecTerm dt) = collectDeclTerm dt
    collectDeclRec (_ :< DeclRecType dt) = collectDeclType dt

    collectDeclType :: Annotated Typed DeclType -> Praxis ()
    collectDeclType dt = case view value dt of
      DeclTypeData _ name typePats cons | not (null typePats) -> do
        lowerState . polyDataDecls %= Map.insert name dt
        forM_ cons $ \(_ :< DataCon conName _) ->
          lowerState . conToDataType %= Map.insert conName name
      _ -> return ()

    collectDeclTerm :: Annotated Typed DeclTerm -> Praxis ()
    collectDeclTerm dt = case view value dt of
      DeclTermVar name (Just qt) _
        | (_ :< Poly _ _ _) <- qt -> lowerState . polyDecls %= Map.insert name dt
      _ -> return ()

    -- Second pass: emit non-polymorphic declarations
    emitDecl :: Annotated Typed Decl -> MonoM ()
    emitDecl ann = case view value ann of
      DeclTerm dt | isPolymorphic dt -> return ()
      DeclRec ds  | any (isPolyRec . view value) ds -> return ()
      DeclType dt | isPolymorphicDT dt -> return ()
      _ -> do
        monoDecl <- monomorphize ann
        topLevelDecls %= (++ [monoDecl])

    isPolymorphicDT :: Annotated Typed DeclType -> Bool
    isPolymorphicDT (_ :< DeclTypeData _ _ typePats _) = not (null typePats)
    isPolymorphicDT _                                  = False

    isPolyRec :: DeclRec Typed -> Bool
    isPolyRec (DeclRecTerm dt) = isPolymorphic dt
    isPolyRec (DeclRecType dt) = isPolymorphicDT dt
