module Check.Type.Generate
  ( run
  ) where

import           Check.State
import           Check.Type.Instance (isInstance)
import           Check.Type.Solve    (assuming, normalize)
import           Check.Type.State
import           Common
import           Inbuilts            (capture, clone, copy, drop, integral)

import           Introspect
import           Praxis
import           Print               ()
import           Stage
import           Term

import           Data.Graph          (SCC (..), stronglyConnComp)
import           Data.List           (nub, sort)
import qualified Data.Map.Strict     as Map
import           Data.Maybe          (isJust)
import qualified Data.Set            as Set
import           Prelude             hiding (drop, log)


run :: IsTerm a => Annotated Kinded a -> TypeM (Annotated Typed a)
run term = do
  term <- generate term
  lift $ display "annotated term" term `ifFlag` debug
  requirements' <- use (typeSolveLocal . requirements)
  lift $ (`ifFlag` debug) $ do
    display "requirements" (separate "\n" [ separate ", " (Set.toList assumptions') <> " --> " <> pretty requirement | (assumptions', requirement) <- nub (sort (Set.toList requirements')) ])
  return term

generate :: IsTerm a => Annotated Kinded a -> TypeM (Annotated Typed a)
generate term = ($ term) $ case typeof (view value term) of
  BindT           -> generateBind
  DeclT           -> generateDecl
  DeclTermT       -> generateDeclTerm
  DeclTypeT       -> generateDeclType
  ExpT            -> generateExp
  ProgramT        -> auto
  QTypeT          -> auto
  TypeT           -> auto
  TypePatT        -> auto
  TypeConstraintT -> auto
  ty              -> error (show ty)
  where
    auto :: (IsTerm a, Annotation Typed a ~ ()) => Annotated Kinded a -> TypeM (Annotated Typed a)
    auto ((src, _) :< term) = ((src, ()) :<) <$> recurseTerm generate term

introCon :: Maybe Source -> Name -> Annotated Typed QType -> TypeM ()
introCon src name qTy = do
  entry <- lift $ (checkState . typeState . conEnv) `uses` Map.lookup name
  case entry of
    Just _ -> lift $ throwAt src $ "constructor " <> pretty name <> " redeclared"
    _      -> lift $ checkState . typeState . conEnv %= Map.insert name qTy

introVar :: Maybe Source -> Name -> Annotated Typed QType -> TypeM Name
introVar src name qTy = do
  rename <- lift $ freshVar name
  lift $ checkState . typeState . varRename %= Map.insert name rename
  Nothing <- lift $ (checkState . typeState . varEnv) `uses` Map.lookup rename -- sanity check
  lift $ checkState . typeState . varEnv %= Map.insert rename (mempty, qTy)
  return rename

introHole :: Annotated Typed QType -> TypeM Name
introHole qTy = do
  name <- lift $ freshVar (mkName "hole")
  Nothing <- lift $ (checkState . typeState . varEnv) `uses` Map.lookup name -- sanity check
  lift $ checkState . typeState . varEnv %= Map.insert name (mempty, qTy)
  return name

lookupCon :: Maybe Source -> Name -> TypeM (Annotated Typed QType)
lookupCon src name = do
  entry <- lift $ (checkState . typeState . conEnv) `uses` Map.lookup name
  case entry of
    Just qTy -> return qTy
    Nothing  -> lift $ throwAt src $ "constructor " <> pretty name <> " is not in scope"

lookupVar :: Name -> TypeM (Maybe (Name, Usage, Annotated Typed QType))
lookupVar name = do
  entry <- lift $ (checkState . typeState . varRename) `uses` Map.lookup name
  let rename = case entry of { Just rename -> rename; Nothing -> name }
  entry <- lift $ (checkState . typeState . varEnv) `uses` Map.lookup rename
  return $ fmap (\(usage, qTy) -> (rename, usage, qTy)) entry

--- | Marks a variable as used, returning the type of the variable.
--- A copy constraint will be generated if the variable has already been used or has been captured.
useVar :: Maybe Source -> Name -> TypeM (Name, Annotated Typed Type, Maybe (Substitution Typed))
useVar src name = do
  result <- lookupVar name
  (rename, usage, qTy) <- case result of
    Just x  -> return x
    Nothing -> lift $ throwAt src $ "variable " <> pretty name <> " is not in scope"
  (ty, subst) <- specializeQType src name qTy
  unless (isJust subst) $ do
    requires [ (src, TypeReasonMultiUse name) :< Requirement (copy ty) | view usedCount usage > 0 ]
  lift $ checkState . typeState . varEnv %= Map.adjust (\(usage, qTy) -> (over usedCount (+ 1) usage, qTy)) rename
  return (rename, ty, subst)

-- | Marks a variable as read, returning the view-type of the variable and the view ref-name.
-- A copy constraint will be generated if the variable has already been used or has been captured.
readVar :: Maybe Source -> Name -> TypeM (Name, Name, Annotated Typed Type)
readVar src name = do
  result <- lookupVar name
  (rename, usage, qTy) <- case result of
    Just x  -> return x
    Nothing -> lift $ throwAt src $ "variable " <> pretty name <> " is not in scope"
  (ty, subst) <- specializeQType src name qTy
  -- reading a polymorphic term is illformed (and unnecessary since every subst is copyable anyway)
  when (isJust subst) $ lift $ throwAt src $ "illegal read of polymorphic variable " <> pretty name
  when (view usedCount usage > 0) $ lift $ throwAt src $ "variable " <> pretty name <> " read after use"
  lift $ checkState . typeState . varEnv %= Map.adjust (\(usage, qTy) -> (over readCount (+ 1) usage, qTy)) rename
  ref@(_ :< TypeRef refName) <- lift freshRef
  return $ (rename, refName, unsourced (TypeApplyOp ref ty))

scope :: Maybe Source -> TypeM a -> TypeM a
scope src block = do
  savedRenames <- lift $ use (checkState . typeState . varRename)
  env0 <- lift $ use (checkState . typeState . varEnv)
  x <- block
  env1 <- lift $ use (checkState . typeState . varEnv)
  let env2 = env1 `Map.difference` env0
  renames' <- lift $ use (checkState . typeState . varRename)
  let
    usage name = case Map.lookup name env2 of { Just (usage, _) -> Just usage; Nothing -> Nothing }
    unusedVars = [ name | (name, rename) <- Map.toList renames', Just usage <- [usage rename], view usedCount usage == 0 && view readCount usage == 0 ]
    -- A variable which is read but never consumed is implicitly dropped at the end of the scope.
    unconsumedVars = [ (name, rename) | (name, rename) <- Map.toList renames', Just usage <- [usage rename], view usedCount usage == 0 && view readCount usage > 0 ]
  lift $ checkState . typeState . varRename .= savedRenames
  lift $ series [ throwAt src ("variable " <> pretty name <> " is not used") | name <- unusedVars ]
  requires [ (src, TypeReasonNotConsumed name) :< Requirement (drop t) | (name, rename) <- unconsumedVars, Just (_, _ :< Mono t) <- [Map.lookup rename env2] ]
  return x

require :: Annotated Typed (Requirement TypeConstraint) -> TypeM ()
require requirement = do
  assumptions' <- use (typeSolveLocal . assumptions)
  requirement <- normalize requirement
  typeSolveLocal . requirements %= Set.insert (assumptions', requirement)

requires :: [Annotated Typed (Requirement TypeConstraint)] -> TypeM ()
requires = mapM_ require

mono :: Annotated Typed Type -> Annotated Typed QType
mono ty = (view source ty, ()) :< Mono ty

specializeTypePat :: Annotated Typed TypePat -> TypeM (Name, Annotated Typed Type)
specializeTypePat (a :< TypePatVar f n) = (\ty -> (n, a :< view value ty)) <$> lift (freshTypeUni f)

specializeQType :: Maybe Source -> Name -> Annotated Typed QType -> TypeM (Annotated Typed Type, Maybe (Substitution Typed))
specializeQType src name (_ :< qTy) = case qTy of
  Poly vs cs ty -> do
    vs' <- traverse specializeTypePat vs
    let
      typeRewrite :: IsTerm a => Annotated Typed a -> Annotated Typed a
      typeRewrite = sub (embedSub f)
      f :: Annotated Typed Type -> Maybe (Annotated Typed Type)
      f (_ :< ty) = case ty of
        TypeVar _  n -> n `lookup` vs'
        _            -> Nothing
    let subst = zip vs (map snd vs')
    requires [ (src, TypeReasonSpecialization name) :< Requirement (typeRewrite c) | c <- cs ]
    return (typeRewrite ty, Just subst)
  Mono ty -> return (ty, Nothing)

join :: Maybe Source -> TypeM a -> TypeM b -> TypeM (a, b)
join src branch1 branch2 = do
  env0 <- lift $ use (checkState . typeState . varEnv)
  x <- branch1
  env1 <- lift $ use (checkState . typeState . varEnv)
  lift $ checkState . typeState . varEnv .= env0
  y <- branch2
  env2 <- lift $ use (checkState . typeState . varEnv)
  -- A variable which is consumed in one branch but not the other is implicitly dropped at the end of the other branch.
  let unbalanced = Map.keys $ Map.filter (\((u1, _), (u2, _)) -> min (view usedCount u1) (view usedCount u2) == 0 && max (view usedCount u1) (view usedCount u2) > 0) $ Map.intersectionWith (,) env1 env2
  requires [ (src, TypeReasonNotConsumedInBranch name) :< Requirement (drop t) | name <- unbalanced, Just (_, _ :< Mono t) <- [Map.lookup name env1] ]
  lift $ checkState . typeState . varEnv .= Map.intersectionWith (\(u1, qTy) (u2, _) -> (u1 <> u2, qTy)) env1 env2
  return (x, y)

closure :: Maybe Source -> TypeM (Tag (Annotated Typed Type) (Exp Typed)) -> TypeM (Tag (Annotated Typed Type) (Exp Typed))
closure src exp = do
  env1 <- lift $ use (checkState . typeState . varEnv)
  (ty :< x) <- scope src exp
  env2 <- lift $ use (checkState . typeState . varEnv)
  globals <- lift $ use (checkState . typeState . globalVars)
  let captures = Map.toList $ Map.map (\((_, qTy), _) -> qTy) $ Map.filter (\((u1, _), (u2, _)) -> view usedCount u2 > view usedCount u1 || view readCount u2 > view readCount u1) $ Map.filterWithKey (\name _ -> not (Set.member name globals)) $ Map.intersectionWith (,) env1 env2
  -- Note: copy restrictions do not apply to polymorphic terms
  requires [ (src, TypeReasonCaptured name) :< Requirement (capture t) | (name, (_ :< Mono t)) <- captures ]
  return (ty :< x)

-- Computes in 'parallel' (c.f. `sequence` which computes in series)
-- For our purposes we require each 'branch' to start with the same type environment TODO kEnv etc
-- The output environments are all contextJoined
parallel :: Maybe Source -> [TypeM a] -> TypeM [a]
parallel _ []     = return []
parallel _ [x]    = (:[]) <$> x
parallel src (x:xs) = do
  (a, as) <- join src x (parallel src xs)
  return (a:as)

generateDecl :: Annotated Kinded Decl -> TypeM (Annotated Typed Decl)
generateDecl (a@(src, _) :< decl) = (a :<) <$> case decl of

  DeclRec decls -> do
    let names = [ name | (_ :< DeclRecTerm (_ :< DeclTermVar name _ _)) <- decls ]
    unless (isDistinct names) $ lift $ throwAt src ("recursive declarations are not distinct" :: String)
    actions <- traverse preDeclare decls
    decls <- series actions
    let
      renames = Set.fromList [ rename | (_ :< DeclRecTerm (_ :< DeclTermVar rename _ _)) <- decls ]
      var :: Annotated Typed Exp -> Set.Set Name
      var (_ :< exp) = case exp of { Var name -> Set.singleton name; SpecializeVar name _ -> Set.singleton name; _ -> Set.empty }
      refs exp = Set.toList (renames `Set.intersection` extract (embedMonoid var) exp)
      sccs = stronglyConnComp [ ((src, rename), rename, refs exp) | (_ :< DeclRecTerm ((src, _) :< DeclTermVar rename _ exp)) <- decls ]
    lift $ series [ throwAt src ("variable " <> pretty rename <> " is not recursive") | AcyclicSCC (src, rename) <- sccs ]
    return (DeclRec decls)
    where
      getTypeFromSig :: Maybe (Annotated Kinded QType) -> TypeM (Annotated Typed QType)
      getTypeFromSig = \case
        Nothing  -> mono <$> lift (freshTypeUni Plain)
        Just ty  -> generate ty
      preDeclare :: Annotated Kinded DeclRec -> TypeM (TypeM (Annotated Typed DeclRec))
      preDeclare (a@(src, _) :< decl) = ((a :<) <$>) <$> case decl of
        DeclRecTerm declTerm@(a :< DeclTermVar name sig exp) -> do
          ty <- getTypeFromSig sig
          rename <- introVar src name ty
          lift $ checkState . typeState . globalVars %= Set.insert rename
          return (DeclRecTerm <$> generateDeclTerm' (Just ty) (a :< DeclTermVar rename sig exp))
        DeclRecType declType -> do
          declType <- generateDeclType declType
          return (return (DeclRecType declType))
        DeclRecTerm (_ :< DeclTermSugar _) -> error "sugar survived desugaring"

  DeclTerm declTerm -> do
    declTerm' <- generateDeclTerm declTerm
    let (_ :< DeclTermVar rename _ _) = declTerm'
    lift $ checkState . typeState . globalVars %= Set.insert rename
    return (DeclTerm declTerm')

  _ -> recurseTerm generate decl


generateDeclType :: Annotated Kinded DeclType -> TypeM (Annotated Typed DeclType)
generateDeclType (a@(src, kind) :< ty) = ((src, ()) :<) <$> case ty of

  DeclTypeDataSugar _ _ _ _ -> error "sugar survived desugaring"

  DeclTypeData mode name typePats alts -> do
    typePats <- traverse generate typePats
    let
      -- The return type of the constructors
      retTy :: Annotated Typed Type
      retTy = foldl (\t1 t2 -> unsourced (TypeApply t1 t2)) (unsourced (TypeCon name)) (map typePatToType typePats) where
        typePatToType ((src, _) :< TypePatVar flavor name) = (src, ()) :< TypeVar flavor name

      buildConType :: Maybe (Annotated Typed Type) -> Annotated Typed QType
      buildConType argTy = case typePats of
        [] -> unsourced (Mono conTy)
        _  -> unsourced (Poly typePats [] conTy)
        where conTy = maybe retTy (\argTy -> unsourced (TypeFn argTy retTy)) argTy

      generateDataCon :: Annotated Kinded DataCon -> TypeM (Annotated Typed DataCon)
      generateDataCon ((src, ()) :< DataCon name argTy) = do
        argTy <- traverse generate argTy
        let qTy = buildConType argTy
        introCon src name qTy
        return ((src, qTy) :< DataCon name argTy)

    alts <- traverse generateDataCon alts
    let
      deduce :: (Annotated Typed Type -> Annotated Typed TypeConstraint) -> [Annotated Typed Type] -> Instance
      deduce mkConstraint args = IsInstanceOnlyIf [ mkConstraint (sub (embedSub f) argTy) | (_ :< DataCon _ (Just argTy)) <- alts ] where
        f (_ :< ty) = case ty of
          TypeVar _  n -> n `lookup` specializedVars
          _            -> Nothing
        specializedVars = zip [ n | (_ :< TypePatVar _ n) <- typePats ] args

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
    return $ DeclTypeData mode name typePats alts



generateDeclTerm :: Annotated Kinded DeclTerm -> TypeM (Annotated Typed DeclTerm)
generateDeclTerm = generateDeclTerm' Nothing

generateDeclTerm' :: Maybe (Annotated Typed QType) -> Annotated Kinded DeclTerm -> TypeM (Annotated Typed DeclTerm)
generateDeclTerm' forwardTy (a@(src, _) :< decl) = ((src, ()) :<) <$> case decl of

  DeclTermSugar _ -> error "sugar survived desugaring"

  DeclTermVar name sig exp -> do
      sig <- traverse generate sig
      case sig of

        Nothing -> do
          exp <- generate exp
          case forwardTy of
            Just (_ :< Mono ty) -> do
              require $ (src, TypeReasonFunctionCongruence name sig) :< Requirement (unsourced (TypeIsEq ty (view annotation exp)))
              return $ DeclTermVar name Nothing exp
            Nothing             -> do
              rename <- introVar src name (mono (view annotation exp))
              return $ DeclTermVar rename Nothing exp
            Just (_ :< Poly _ _ _) -> error "generateDeclTerm: polymorphic forward type without a signature"

        Just sig'@(_ :< Mono ty) -> do
          exp <- generateExp exp
          require $ (src, TypeReasonFunctionCongruence name sig) :< Requirement (unsourced (TypeIsEq ty (view annotation exp)))
          case forwardTy of
            Just _  -> do
              -- forwardTy is sig, so a FnCongruence constraint is redundant (covered by the above FnSignature constraint)
              return $ DeclTermVar name sig exp
            Nothing -> do
              rename <- introVar src name sig'
              return $ DeclTermVar rename sig exp

        Just sig'@(_ :< Poly _ cs ty) -> do
          env <- lift $ use (checkState . instanceEnv)
          sequence_ [ lift $ throwAt src ("redundant constraint: " <> written constraint)
                    | constraint@((src, _) :< TypeIsInstance cls t) <- cs, isInstance env cls t ]
          exp <- assuming cs $ do
            exp <- generateExp exp
            require $ (src, TypeReasonFunctionCongruence name sig) :< Requirement (unsourced (TypeIsEq ty (view annotation exp)))
            return exp
          case forwardTy of
            Just _  -> do
              -- forwardTy is sig, so a FnCongruence constraint is redundant (covered by the above FnSignature constraint)
              return $ DeclTermVar name sig exp
            Nothing -> do
              rename <- introVar src name sig'
              return $ DeclTermVar rename sig exp


-- | The lifetime of globals, which never ends.
staticRef :: Annotated Typed Type
staticRef = unsourced (TypeRef (mkName "'static"))

generateInteger :: Maybe Source -> Integer -> TypeM (Annotated Typed Type)
generateInteger src n = do
  ty <- lift $ freshTypeUni Value
  require $ (src, TypeReasonIntegerLiteral n) :< Requirement (integral ty)
  require $ (src, TypeReasonIntegerLiteral n) :< Requirement (unsourced (TypeIsIntegralOver ty n))
  return $ ty

generateExp :: Annotated Kinded Exp -> TypeM (Annotated Typed Exp)
generateExp (a@(src, _) :< exp) = (\(ty :< exp) -> (src, ty) :< exp) <$> case exp of

  Apply exp1 exp2 -> do
    retTy <- lift $ freshTypeUni Plain
    exp1 <- generateExp exp1
    exp2 <- generateExp exp2
    require $ (src, TypeReasonApply ((src, retTy) :< Apply exp1 exp2)) :< Requirement (unsourced (TypeIsEq (view annotation exp1) (unsourced (TypeFn (view annotation exp2) retTy))))
    return (retTy :< Apply exp1 exp2)

  Case exp alts -> do
    exp <- generateExp exp
    alts <- parallel src (map generateAlt alts)
    ty1 <- equals (map fst alts) TypeReasonCaseCongruence
    ty2 <- equals (map snd alts) TypeReasonCaseCongruence
    require $ (src, TypeReasonCaseCongruence) :< Requirement (unsourced (TypeIsEq (view annotation exp) ty1)) -- TODO probably should pick a better name for this
    return (ty2 :< Case exp alts)

  Con name -> do
    qTy <- lookupCon src name
    (ty, subst) <- specializeQType src name qTy
    case subst of
      Just subst -> return (ty :< SpecializeCon name subst)
      Nothing    -> return (ty :< Con name)

  Defer exp1 exp2 -> do
    exp1 <- generateExp exp1
    exp2 <- generateExp exp2
    return (view annotation exp1 :< Defer exp1 exp2)

  If condExp thenExp elseExp -> do
    condExp <- generateExp condExp
    (thenExp, elseExp) <- join src (generateExp thenExp) (generateExp elseExp)
    require $ (src, TypeReasonIfCondition) :< Requirement (unsourced (TypeIsEq (view annotation condExp) (unsourced (TypeCon (mkName "Bool")))))
    require $ (src, TypeReasonIfCongruence) :< Requirement (unsourced (TypeIsEq (view annotation thenExp) (view annotation elseExp)))
    return (view annotation thenExp :< If condExp thenExp elseExp)

  Lambda pat exp -> closure src $ do
    pat <- generatePat pat
    exp <- generateExp exp
    let ty = unsourced (TypeFn (view annotation pat) (view annotation exp))
    return (ty :< Lambda pat exp)

  Let bind exp -> scope src $ do
    bind <- generateBind bind
    exp <- generateExp exp
    return (view annotation exp :< Let bind exp)

  -- TODO pull from environment?
  Lit lit -> ((\ty -> ty :< Lit lit) <$>) $ case lit of
    Integer n
      -> generateInteger src n
    Bool _
      -> return (unsourced (TypeCon (mkName "Bool")))
    Char _
      -> return (unsourced (TypeCon (mkName "Char")))
    String _ -> do
      op <- lift $ freshTypeUni View
      return (unsourced (TypeApplyOp op (unsourced (TypeCon (mkName "String")))))

  Read name exp -> do
    (rename, refName, refType) <- readVar src name
    Just (usage0, qTy) <- lift $ (checkState . typeState . varEnv) `uses` Map.lookup rename
    lift $ (checkState . typeState . varEnv) %= Map.adjust (\(usage, _) -> (usage, mono refType)) rename
    -- Within the read, the variable refers to the reference (even if the variable is a global)
    exp <- saveLift (checkState . typeState . globalVars) $ do
      lift $ checkState . typeState . globalVars %= Set.delete rename
      generateExp exp
    Just (usage1, _) <- lift $ (checkState . typeState . varEnv) `uses` Map.lookup rename
    unless (view usedCount usage1 > 0) $ lift $ throwAt src ("variable " <> pretty name <> " is not used in read")
    -- Uses within the read are of the reference, not of the variable itself, so the use count is restored.
    lift $ (checkState . typeState . varEnv) %= Map.adjust (const (set usedCount (view usedCount usage0) usage1, qTy)) rename
    let ty = view annotation exp
    require $ (src, TypeReasonRead name) :< Requirement (unsourced (TypeIsRefFree ty refName))
    return (ty :< Read rename exp)

  Pair exp1 exp2 -> do
    exp1 <- generateExp exp1
    exp2 <- generateExp exp2
    let ty = unsourced (TypePair (view annotation exp1) (view annotation exp2))
    return (ty :< Pair exp1 exp2)

  Seq exp1 exp2 -> do
    exp1 <- generateExp exp1
    exp2 <- generateExp exp2
    return (view annotation exp2 :< Seq exp1 exp2)

  Sig exp ty -> do
    exp <- generateExp exp
    ty <- generate ty
    require $ (src, TypeReasonSignature ty) :< Requirement (unsourced (TypeIsSub (view annotation exp) ty))
    return (ty :< Sig exp ty)

  Switch alts -> do
    alts <- generateSwitch alts
    ty <- equals (map snd alts) TypeReasonSwitchCongruence
    return (ty :< Switch alts)
    where
      -- Conditions are evaluated in turn until one holds, so a switch is a nest of ifs.
      -- Nothing is reachable after the last condition fails (the switch is inexhaustive), so there is nothing to join with.
      generateSwitch :: [(Annotated Kinded Exp, Annotated Kinded Exp)] -> TypeM [(Annotated Typed Exp, Annotated Typed Exp)]
      generateSwitch [] = return []
      generateSwitch ((cond, exp) : alts) = do
        cond <- generateExp cond
        require $ (view source cond, TypeReasonSwitchCondition) :< Requirement (unsourced (TypeIsEq (view annotation cond) (unsourced (TypeCon (mkName "Bool")))))
        (exp, alts) <- case alts of
          [] -> (\exp -> (exp, [])) <$> generateExp exp
          _  -> join src (generateExp exp) (generateSwitch alts)
        return ((cond, exp) : alts)

  Unit -> do
    let ty = unsourced TypeUnit
    return (ty :< Unit)

  Var name -> do
    result <- lookupVar name
    globals <- lift $ use (checkState . typeState . globalVars)
    case result of
      Just (rename, _, qTy) | rename `Set.member` globals -> do
        -- A global is immortal and immutable, so it is never consumed: a use of a global is a read with a static lifetime.
        (ty, subst) <- specializeQType src name qTy
        let ty' = unsourced (TypeApplyOp staticRef ty)
        case subst of
          Just subst -> return (ty' :< SpecializeVar rename subst)
          Nothing    -> return (ty' :< Var rename)
      Just _ -> do
        (rename, ty, subst) <- useVar src name
        case subst of
          Just subst -> return (ty :< SpecializeVar rename subst)
          Nothing    -> return (ty :< Var rename)
      Nothing -> do
        entry <- lift $ (checkState . typeState . inbuiltEnv) `uses` Map.lookup name
        case entry of
          Just (inbuilt, qTy) -> do
            (ty, subst) <- specializeQType src name qTy
            return (ty :< Inbuilt inbuilt (maybe [] (map snd) subst))
          Nothing -> lift $ throwAt src $ "variable " <> pretty name <> " is not in scope"

  Where exp decls -> scope src $ do
    decls <- traverse generateDeclTerm decls
    exp <- generateExp exp
    return (view annotation exp :< Where exp decls)

  Closure _ _ -> error "closure before type checking"

  Inbuilt _ _ -> error "inbuilt before type checking"

  SpecializeCon _ _ -> error "specialization before type checking"

  SpecializeVar _ _ -> error "specialization before type checking"

  Sugar _ -> error "sugar survived desugaring"


equals :: (IsTerm a, Annotation Typed a ~ Annotated Typed Type) => [Annotated Typed a] -> TypeReason -> TypeM (Annotated Typed Type)
equals exps = equals' $ map (\((src, ty) :< _) -> (src, ty)) exps where
  equals' :: [(Maybe Source, Annotated Typed Type)] -> TypeReason -> TypeM (Annotated Typed Type)
  equals' [] _ = error "equals: no types"
  equals' ((_, ty):tys) reason = requires [ (src, reason) :< Requirement (unsourced (TypeIsEq ty ty')) | (src, ty') <- tys ] >> return ty

generateBind :: Annotated Kinded Bind -> TypeM (Annotated Typed Bind)
generateBind (a@(src, _) :< Bind pat exp) = do
  exp <- generateExp exp
  pat <- generatePat pat
  require $ (src, TypeReasonBind (a :< Bind pat exp)) :< Requirement (unsourced (TypeIsEq (view annotation pat) (view annotation exp)))
  return (a :< Bind pat exp)

generateAlt :: (Annotated Kinded Pat, Annotated Kinded Exp) -> TypeM (Annotated Typed Pat, Annotated Typed Exp)
generateAlt (pat, exp) = scope (view source pat) $ do
  pat <- generatePat pat
  exp <- generateExp exp
  return (pat, exp)

generatePat :: Annotated Kinded Pat -> TypeM (Annotated Typed Pat)
generatePat pat = do
  let names = extract (embedMonoid f) pat
      f (_ :< pat) = case pat of
        PatVar n  -> [n]
        PatAt n _ -> [n]
        _         -> []
  unless (isDistinct names) $ lift $ throwAt (view source pat) ("variables are not distinct" :: String)
  (_, pat, _) <- generatePat' id pat
  return pat

generatePat' :: (Annotated Typed Type -> Annotated Typed Type) -> Annotated Kinded Pat -> TypeM (Annotated Typed Type, Annotated Typed Pat, Bool)
generatePat' wrap ((src, _) :< pat) = (\(ty, pat, aliased) -> (ty, (src, wrap ty) :< pat, aliased)) <$> case pat of

  PatAt name pat -> do
    (ty, pat, aliased) <- generatePat' wrap pat
    rename <- introVar src name (mono ty)
    when aliased $ require $ (src, TypeReasonMultiAlias name) :< Requirement (copy ty)
    return (ty, PatAt rename pat, True)

  PatData name pat -> do
    qTy <- lookupCon src name
    (conTy, _) <- specializeQType src name qTy
    layer <- freshLayer
    case (conTy, pat) of
      (_ :< TypeFn argTy retTy, Just pat) -> do
        (patArgTy, pat, aliased) <- generatePat' (wrap . layer) pat
        require $ (src, TypeReasonConstructor name) :< Requirement (unsourced (TypeIsEq patArgTy argTy))
        return (layer retTy, PatData name (Just pat), aliased)
      (_ :< TypeFn _ _, Nothing) -> lift $ throwAt src $ "missing argument in constructor pattern " <> pretty name
      (_, Just _) -> lift $ throwAt src $ "unexpected argument in constructor pattern " <> pretty name
      (_, Nothing) -> return (layer conTy, PatData name Nothing, False)

  PatHole -> do
    -- treat this as a variable, so that it is dropped like any other unused variable
    ty <- lift $ freshTypeUni Plain
    name <- introHole (mono (wrap ty))
    -- the discarded value must be disposable
    require $ (src, TypeReasonHole) :< Requirement (drop (wrap ty))
    return (ty, PatVar name, False)

  -- TODO think about how view literals would work, e.g. x@"abc"
  PatLit lit -> (\ty -> (ty, PatLit lit, False)) <$> case lit of
    Bool _    -> return (unsourced (TypeCon (mkName "Bool")))
    Char _    -> return (unsourced (TypeCon (mkName "Char")))
    Integer n -> generateInteger src n
    String _  -> return (unsourced (TypeCon (mkName "String")))

  PatPair pat1 pat2 -> do
    layer <- freshLayer
    (ty1, pat1, aliased1) <- generatePat' (wrap . layer) pat1
    (ty2, pat2, aliased2) <- generatePat' (wrap . layer) pat2
    let ty = layer (unsourced (TypePair ty1 ty2))
    return (ty, PatPair pat1 pat2, aliased1 || aliased2)

  PatUnit -> do
    let ty = unsourced TypeUnit
    return (ty, PatUnit, False)

  PatVar name -> do
    ty <- lift $ freshTypeUni Plain
    rename <- introVar src name (mono (wrap ty))
    return (ty, PatVar rename, True)

  where
    freshLayer :: TypeM (Annotated Typed Type -> Annotated Typed Type)
    freshLayer = do
      op <- lift $ freshTypeUni View
      return $ \ty -> unsourced (TypeApplyOp op ty)
