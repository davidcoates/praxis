module Check.Kind.Generate
  ( run
  ) where

import           Check.Kind.State
import           Check.State
import           Common
import           Inbuilts

import           Introspect
import           Praxis
import           Prelude             hiding (drop)
import           Print
import           Stage
import           Term

import           Control.Monad       (forM_)
import           Control.Monad.Trans (lift)
import           Data.Graph          (SCC (..), stronglyConnComp)
import           Data.List           (nub, sort)
import qualified Data.Map.Strict     as Map
import qualified Data.Set            as Set


run :: IsTerm a => Annotated Bare a -> KindM (Annotated Kinded a)
run term = do
  term <- generate term
  lift $ display "annotated term" term `ifFlag` debug
  requirements' <- use (kindSolveLocal . requirements)
  lift $ display "requirements" (separate "\n" (nub . sort $ Set.toList requirements')) `ifFlag` debug
  return term

generate :: IsTerm a => Annotated Bare a -> KindM (Annotated Kinded a)
generate term = ($ term) $ case typeof (view value term) of
  BindT           -> auto
  DataConT        -> generateDataCon
  DeclT           -> generateDecl
  DeclTermT       -> generateDeclTerm
  DeclTypeT       -> generateDeclType
  ExpT            -> auto
  PatT            -> auto
  ProgramT        -> auto
  QTypeT          -> generateQType
  TypeT           -> generateType
  TypeConstraintT -> auto
  TypePatT        -> generateTypePat
  ty              -> error (show ty)
  where
    auto :: (IsTerm a, Annotation Bare a ~ Annotation Kinded a) => Annotated Bare a -> KindM (Annotated Kinded a)
    auto = value (recurseTerm generate)

introCon :: Maybe Source -> Name -> Annotated Kinded Kind -> KindM ()
introCon src name kind = do
  entry <- lift $ (checkState . kindState . typeConEnv) `uses` Map.lookup name
  case entry of
    Just _ -> lift $ throwAt src $ "type " <> pretty name <> " redeclared"
    _      -> lift $ checkState . kindState . typeConEnv %= Map.insert name kind

introVar :: Maybe Source -> Flavor -> Name -> Annotated Kinded Kind -> KindM Name
introVar src flavor name kind = do
  rename <- lift $ freshVar name
  typeVarRenameLocal %= Map.insert name rename
  Nothing <- typeVarEnvLocal `uses` Map.lookup rename -- sanity check
  typeVarEnvLocal %= Map.insert rename (flavor, kind)
  return rename

lookupCon :: Maybe Source -> Name -> KindM (Annotated Kinded Kind)
lookupCon src name = do
  entry <- lift $ (checkState . kindState . typeConEnv) `uses` Map.lookup name
  case entry of
    Just kind -> return kind
    Nothing   -> lift $ throwAt src $ "type " <> pretty name <> " is not in scope"

lookupVar :: Maybe Source -> Flavor -> Name -> KindM (Name, Annotated Kinded Kind)
lookupVar src flavor name = do
  entry <- (typeVarRenameLocal) `uses` Map.lookup name
  let rename = case entry of { Just rename -> rename; Nothing -> name }
  entry <- typeVarEnvLocal `uses` Map.lookup rename
  case entry of
    Just (flavor', kind)
      | flavor == flavor' -> return (rename, kind)
      | otherwise         -> lift $ throwAt src $ "type variable " <> pretty (var flavor) <> " is bound as " <> pretty (var flavor')
    Nothing -> lift $ throwAt src $ "type variable " <> pretty name <> " is not in scope"
  where
    var flavor = unsourced (TypeVar flavor name) :: Annotated Bare Type

checkDistinct :: Maybe Source -> [Annotated s TypePat] -> KindM ()
checkDistinct src typePats = do
  let names = map (\(_ :< TypePatVar _ name) -> name) typePats
  unless (isDistinct names) $ lift $ throwAt src ("type variables are not distinct" :: String)

scope :: KindM a -> KindM a
scope = save typeVarRenameLocal

require :: Annotated Kinded (Requirement KindConstraint) -> KindM ()
require requirement = kindSolveLocal . requirements %= Set.insert requirement

generateType :: Annotated Bare Type -> KindM (Annotated Kinded Type)
generateType (a@(src, _) :< ty) = (\(kind :< ty) -> ((src, kind) :< ty)) <$> case ty of

    TypeApply ty1 ty2 -> do
      ty1 <- generateType ty1
      ty2 <- generateType ty2
      argKind <- lift freshKindUni
      retKind <- lift freshKindUni
      let reason = KindReasonTypeApply ((src, retKind) :< TypeApply ty1 ty2)
      require $ (src, reason) :< Requirement (unsourced (KindIsEq (view annotation ty1) (unsourced (KindFn argKind retKind))))
      require $ (src, reason) :< Requirement (unsourced (KindIsSub (view annotation ty2) argKind))
      return (retKind :< TypeApply ty1 ty2)

    TypeApplyOp ty1 ty2 -> do
      ty1 <- generateType ty1
      ty2 <- generateType ty2
      require $ (src, KindReasonTypeApplyOp ((src, unsourced KindType) :< TypeApplyOp ty1 ty2)) :< Requirement (unsourced (KindIsEq (view annotation ty2) (unsourced KindType)))
      return (unsourced KindType :< TypeApplyOp ty1 ty2)

    TypeCon con -> do
      kind <- lookupCon src con
      return (kind :< TypeCon con)

    TypeFn ty1 ty2 -> do
      ty1 <- generateType ty1
      ty2 <- generateType ty2
      require $ (src, KindReasonType ty1) :< Requirement (unsourced (KindIsEq (view annotation ty1) (unsourced KindType)))
      require $ (src, KindReasonType ty2) :< Requirement (unsourced (KindIsEq (view annotation ty2) (unsourced KindType)))
      return (unsourced KindType :< TypeFn ty1 ty2)

    TypeUnit -> do
      return (unsourced KindType :< TypeUnit)

    TypeIdentityOp -> return (unsourced KindView :< TypeIdentityOp)

    TypeSetOp tys -> do
      tys <- traverse generateType (Set.toList tys)
      let
        checkRefOrView :: Annotated Kinded Type -> KindM ()
        checkRefOrView ty = case view value (view annotation ty) of
          KindRef  -> return ()
          KindView -> return ()
          _        -> lift $ throwAt (view source ty) $ "type " <> written ty <> " is in a type operator set but is not a type operator"
      traverse checkRefOrView tys
      let
        isRef = all (\op -> view value (view annotation op) == KindRef) tys
      return (unsourced (if isRef then KindRef else KindView) :< TypeSetOp (Set.fromList tys))

    TypePair ty1 ty2 -> do
      ty1 <- generateType ty1
      ty2 <- generateType ty2
      require $ (src, KindReasonType ty1) :< Requirement (unsourced (KindIsEq (view annotation ty1) (unsourced KindType)))
      require $ (src, KindReasonType ty2) :< Requirement (unsourced (KindIsEq (view annotation ty2) (unsourced KindType)))
      return (unsourced KindType :< TypePair ty1 ty2)

    TypeVar flavor var -> do
      (var, kind) <- lookupVar src flavor var
      return (kind :< TypeVar flavor var)

    TypeRef _ -> error "reference label before kind checking"

    TypeUni _ _ -> error "type unknown before kind checking"


-- TODO tidy this one up
generateTypePat :: Annotated Bare TypePat -> KindM (Annotated Kinded TypePat)
generateTypePat typePat@((src, _) :< TypePatVar f var) = case f of

  Plain -> do
    kind <- lift freshKindUni
    var <- introVar src Plain var kind
    let typePat = (src, kind) :< TypePatVar f var
    require $ (src, KindReasonTypePat typePat) :< Requirement (unsourced (KindIsPlain kind))
    return typePat

  Ref -> do
    let kind = unsourced KindRef
    var <- introVar src Ref var kind
    let typePat = (src, kind) :< TypePatVar f var
    return typePat

  Value -> do
    kind <- lift freshKindUni
    var <- introVar src Value var kind
    let typePat = (src, kind) :< TypePatVar f var
    require $ (src, KindReasonTypePat typePat) :< Requirement (unsourced (KindIsPlain kind))
    return typePat

  View -> do
    let kind = unsourced KindView
    var <- introVar src View var kind
    let typePat = (src, kind) :< TypePatVar f var
    return typePat


generateDataCon :: Annotated Bare DataCon -> KindM (Annotated Kinded DataCon)
generateDataCon (a@(src, _) :< DataCon name arg) = do
  arg <- traverse generate arg
  forM_ arg $ \arg -> require $ (src, KindReasonType arg) :< Requirement (unsourced (KindIsEq (view annotation arg) (unsourced KindType))) -- TODO should just match kind of data type?
  return (a :< DataCon name arg)


generateDecl :: Annotated Bare Decl -> KindM (Annotated Kinded Decl)
generateDecl (a :< decl) = (a :<) <$> case decl of

  DeclRec decls -> do
    actions <- traverse preDeclare decls
    decls <- series actions
    let
      names = Set.fromList [ name | (_ :< DeclRecType (_ :< DeclTypeData _ name _ _)) <- decls ]
      con :: Annotated Kinded Type -> Set.Set Name
      con (_ :< ty) = case ty of { TypeCon name -> Set.singleton name; _ -> Set.empty }
      refs alts = Set.toList (names `Set.intersection` foldMap (extract (embedMonoid con)) alts)
      sccs = stronglyConnComp [ ((src, name), name, refs alts) | (_ :< DeclRecType ((src, _) :< DeclTypeData _ name _ alts)) <- decls ]
    lift $ series [ throwAt src ("type " <> pretty name <> " is not recursive") | AcyclicSCC (src, name) <- sccs ]
    storeGroup [ declType | (_ :< DeclRecType declType) <- decls ]
    return (DeclRec decls)
     where
      declTypeName (_ :< DeclTypeData _ name _ _) = name
      declTypeName (_ :< DeclTypeDataSugar _ _ _ _) = error "sugar survived desugaring"
      preDeclare :: Annotated Bare DeclRec -> KindM (KindM (Annotated Kinded DeclRec))
      preDeclare (a@(src, _) :< decl) = case decl of
        DeclRecTerm declTerm -> return $ (\declTerm -> a :< DeclRecTerm declTerm) <$> generateDeclTerm declTerm
        DeclRecType declType -> do { kind <- lift freshKindUni; introCon src (declTypeName declType) kind; return ((\declType -> a :< DeclRecType declType) <$> generateDeclType' (Just kind) declType) }

  DeclType declType -> do
    declType <- generateDeclType declType
    storeGroup [declType]
    return (DeclType declType)

  _ -> recurseTerm generate decl


-- | Records how each data type in a group (a data type, or those of a rec block) stores its parameters, and rejects an
-- unboxed data type whose layout would be infinite.
storeGroup :: [Annotated Kinded DeclType] -> KindM ()
storeGroup decls = do
  env <- lift $ use (checkState . kindState . storageEnv)
  let
    paramNames params = [ name | (_ :< TypePatVar _ name) <- params ]
    boxed = Map.fromList [ (name, map (const Indirect) params) | (_ :< DeclTypeData DataBoxed name params _) <- decls ]
    unboxed = [ (src, name, paramNames params, [ ty | (_ :< DataCon _ (Just ty)) <- alts ]) | ((src, _) :< DeclTypeData DataUnboxed name params alts) <- decls ]
    groupParams = Map.fromList [ (name, params) | (_, name, params, _) <- unboxed ]

    -- The names (parameters, and unboxed data types of the group) a value of the type holds inline, given the contents
    -- of the group's unboxed data types.
    inline :: Map.Map Name (Set.Set Name) -> Annotated Kinded Type -> Set.Set Name
    inline contents ty = case view value ty of
      TypeVar _ name  -> Set.singleton name
      TypePair a b    -> inline contents a <> inline contents b
      TypeApplyOp _ t -> inline contents t
      TypeApply _ _   -> apply ty []
      TypeCon _       -> apply ty []
      TypeFn _ _      -> Set.empty
      TypeUnit        -> Set.empty
      TypeIdentityOp  -> Set.empty
      TypeRef _       -> Set.empty
      TypeSetOp _     -> Set.empty
      TypeUni _ _     -> error "storeGroup: unexpected type unknown"
      where
        apply (_ :< TypeApply f arg) args = apply f (arg : args)
        apply (_ :< TypeCon name) args
          | Just params <- Map.lookup name groupParams =
              Set.insert name (substitute (zip params (map (inline contents) args)) (contents Map.! name))
          | null args = Set.empty
          | otherwise = foldMap (inline contents) [ arg | (arg, Inline) <- zip args ((boxed `Map.union` env) Map.! name) ]
        apply (_ :< TypeVar _ name) args = Set.insert name (foldMap (inline contents) args)
        apply ty _ = error ("storeGroup: unexpected type constructor " ++ fold (pretty ty))
        substitute sub names = Set.unions (Set.filter (`notElem` map fst sub) names : [ held | (param, held) <- sub, param `Set.member` names ])

    -- Note: The contents only grow and are bounded by the group's names and parameters, so the iteration terminates.
    step contents = Map.fromList [ (name, foldMap (inline contents) payloads) | (_, name, _, payloads) <- unboxed ]
    fixpoint contents = let contents' = step contents in if contents' == contents then contents else fixpoint contents'
    contents = fixpoint (Map.map (const Set.empty) groupParams)

    storage = Map.fromList [ (name, [ if param `Set.member` (contents Map.! name) then Inline else Indirect | param <- params ]) | (_, name, params, _) <- unboxed ]
  lift $ series [ throwAt src ("recursive datatype " <> pretty name <> " can not be unboxed") | (src, name, _, _) <- unboxed, name `Set.member` (contents Map.! name) ]
  lift $ checkState . kindState . storageEnv %= Map.union (storage `Map.union` boxed)


generateDeclType :: Annotated Bare DeclType -> KindM (Annotated Kinded DeclType)
generateDeclType = generateDeclType' Nothing

generateDeclType' :: Maybe (Annotated Kinded Kind) -> Annotated Bare DeclType -> KindM (Annotated Kinded DeclType)
generateDeclType' forwardKind ((src, _) :< ty) = case ty of

  DeclTypeDataSugar _ _ _ _ -> error "sugar survived desugaring"

  DeclTypeData mode name args alts -> do
    (args, alts) <- scope $ do
        checkDistinct src args
        args <- traverse generate args
        alts <- traverse generate alts
        return (args, alts)
    kind <- case forwardKind of
      Just kind -> return kind
      Nothing   -> do
        kind <- lift freshKindUni
        introCon src name kind
        return kind
    let
      mkKind :: [Annotated Kinded TypePat] -> Annotated Kinded Kind
      mkKind args = case args of
        []         -> unsourced KindType
        (arg:args) -> unsourced (KindFn (view annotation arg) (mkKind args))
    require $ (src, KindReasonData name args) :< Requirement (unsourced (kind `KindIsEq` mkKind args))
    let
      deduce :: (Annotated Typed Type -> Annotated Typed TypeConstraint) -> [Annotated Typed Type] -> (InstanceOrigin, Instance)
      -- FIXME: remove cast
      deduce mkConstraint args' = (Trivial, IsInstanceOnlyIf [ mkConstraint (sub (embedSub f) (cast conType)) | (_ :< DataCon _ (Just conType)) <- alts ]) where
        f (_ :< ty) = case ty of
          TypeVar _  n -> n `lookup` specializedVars
          _            -> Nothing
        specializedVars = zip (map (\(a :< TypePatVar _ n) -> n) args) args'
        cast :: forall a. IsTerm a => Annotated Kinded a -> Annotated Typed a
        cast ((src, _) :< term) = case termT :: TermT a of
          TypeT -> (src, ()) :< runIdentity (recurseTerm (Identity . cast) term)
          _     -> error "cast: unexpected term"

      instances = case mode of
        DataUnboxed -> Map.fromList
          [ (Clone,   deduce clone)
          , (Drop,    deduce drop)
          , (Copy,    deduce copy)
          , (Capture, deduce capture)
          ]
        DataBoxed -> Map.fromList
          [ (Clone,   deduce clone)
          , (Drop,    deduce drop)
          ]

    lift $ checkState . instanceEnv %= Map.insert name instances
    return $ (src, kind) :< DeclTypeData mode name args alts



generateDeclTerm :: Annotated Bare DeclTerm -> KindM (Annotated Kinded DeclTerm)
generateDeclTerm (a@(src, _) :< decl) = ((src, ()) :<) <$> case decl of

  DeclTermVar name (Just sig@((src, _) :< qTy@(Poly vs _ _))) exp -> scope $ do
    checkDistinct src vs
    sig <- ((src, ()) :<) <$> recurseTerm generate qTy
    exp <- generate exp
    return $ DeclTermVar name (Just sig) exp

  _ -> recurseTerm generate decl


generateQType :: Annotated Bare QType -> KindM (Annotated Kinded QType)
generateQType (a@(src, _) :< qTy) = ((src, ()) :<) <$> case qTy of

  Poly vs _ _ -> checkDistinct src vs >> (scope $ recurseTerm generate qTy)

  _           -> recurseTerm generate qTy
