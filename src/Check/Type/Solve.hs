{-# LANGUAGE ImpredicativeTypes #-}

module Check.Type.Solve
  ( assumeFromQType
  , run
  , normalize
  ) where

import           Check.Solve
import           Check.State
import           Check.Type.Instance
import           Check.Type.State
import           Common
import           Inbuilts            (copy)
import           Introspect
import           Praxis
import           Stage
import           Term

import           Control.Applicative (liftA2)
import           Control.Monad       (foldM, join)
import           Control.Monad.Trans (lift)
import           Data.List           (foldl', nub, partition, sort)
import qualified Data.Map.Strict     as Map
import           Data.Maybe          (fromMaybe, listToMaybe)
import           Data.Set            (Set)
import qualified Data.Set            as Set


-- | Apply a TypeM transformation to a field in PraxisState.
liftUpdate :: Lens' PraxisState a -> (a -> TypeM a) -> TypeM ()
liftUpdate l f = lift (use l) >>= f >>= lift . (l .=)

run :: IsTerm a => Annotated Typed a -> TypeM (Annotated Typed a)
run term = do
  -- TODO pretty ugly to do this here
  liftUpdate (checkState . typeState . varEnv) (traverse (second normalize))
  liftUpdate (checkState . typeState . conEnv) (traverse normalize)
  modifyM (typeSolveLocal . requirements) normalizeSet
  modifyM (typeSolveLocal . assumptions)  normalizeSet
  term <- normalize term
  term <- solve typeSolveLocal reduce term
  term <- tryDefault term
  return term

assertNormalized :: (IsTerm a, Eq (a Typed))  => Annotated Typed a -> TypeM ()
assertNormalized term = do
  term' <- normalize term
  when (term /= term') $ lift $ throw ("unnormalized: " <> pretty term <> " vs " <> pretty term')
  return ()

reduce :: Disambiguating (Reducer TypeM Typed)
reduce disambiguate (a :< constraint) = assertNormalized (a :< constraint) >> case constraint of

  TypeIsEq ty1 ty2 | ty1 == ty2 -> return tautology

  TypeIsEq (_ :< TypeUni Value x) ty
    | x `Set.member` typeUnis ty -> return contradiction
    | otherwise                  -> solvedWithSubgoals (x `is` view value ty) [ Subgoal (a :< TypeIsValue ty) ]

  TypeIsEq op1 op2@(_ :< TypeUni Value _) -> return $ subgoals [ Subgoal (a :< TypeIsEq op2 op1) ] -- handled by the above case

  TypeIsEq (_ :< TypeUni Plain x) ty
    | x `Set.member` typeUnis ty -> return contradiction
    | otherwise                  -> solved (x `is` view value ty)

  TypeIsEq op1 op2@(_ :< TypeUni Plain _) -> return $ subgoals [ Subgoal (a :< TypeIsEq op2 op1) ] -- handled by the above case

  TypeIsEq op1@(_ :< TypeUni View x) op2 -> do
    let op2' = op2 `removeTypeOp` op1
    solved (x `is` view value op2')

  TypeIsEq op1 op2@(_ :< TypeUni View _) -> return $ subgoals [ Subgoal (a :< TypeIsEq op2 op1) ] -- handled by the above case

  TypeIsEq op1@(_ :< TypeUni Ref x) op2 -> do
    let op2' = op2 `removeTypeOp` op1
    solvedWithSubgoals (x `is` (view value op2')) [ Subgoal (a :< TypeIsRef op1) ]

  TypeIsEq op1 op2@(_ :< TypeUni Ref _) -> return $ subgoals [ Subgoal (a :< TypeIsEq op2 op1) ] -- handled by the above case

  TypeIsEq ty1 ty2
    | (Just (n1, ty1s), Just (n2, ty2s)) <- (unapplyTypeCon ty1, unapplyTypeCon ty2) ->
      if n1 == n2
        then return $ subgoals (zipWith (\ty1 ty2 -> Subgoal (a :< TypeIsEq ty1 ty2)) ty1s ty2s)
        else return contradiction

  TypeIsEq (_ :< TypePair ty1 ty2) (_ :< TypePair ty3 ty4) -> return $ subgoals [ Subgoal (a :< TypeIsEq ty1 ty3), Subgoal (a :< TypeIsEq ty2 ty4) ]

  TypeIsEq (_ :< TypeFn ty1 ty2) (_ :< TypeFn ty3 ty4) -> return $ subgoals [ Subgoal (a :< TypeIsEq ty1 ty3), Subgoal (a :< TypeIsEq ty2 ty4) ]

  TypeIsEq ty1'@(_ :< TypeApplyOp _ _) ty2' -> do
    let
      (op1, ty1) = splitTypeOp ty1'
      (op2, ty2) = splitTypeOp ty2'
    let
      split = subgoals [ Subgoal (a :< TypeIsEq ty1 ty2), Subgoal (a :< TypeIsEqIfAffine op1 op2 ty1) ]
    if disambiguate
      then return split
      else case (view value ty1, view value ty2) of
        (TypeUni Plain _, _) -> return skip
        (_, TypeUni Plain _) -> return skip
        _                    -> return split

  TypeIsEq ty1 ty2@(_ :< TypeApplyOp _ _) -> reduce disambiguate (a :< TypeIsEq ty2 ty1) -- handled by the above case

  TypeIsEq op1@(_ :< TypeIdentityOp) op2 -> do
    case isRef op2 of
      Yes -> return contradiction
      Variable -> return contradiction
      _ -> do
        let viewUnis = [ (x, TypeIdentityOp) | (_ :< TypeUni View x) <- Set.toList (expandTypeOps op2) ]
        solved (are viewUnis)

  TypeIsEq op1 op2@(_ :< TypeIdentityOp) -> return $ subgoals [ Subgoal (a :< TypeIsEq op2 op1) ] -- handled by the above case

  TypeIsEq op1 op2 | isTypeOp op1, not (Set.null (typeUnis op1 <> typeUnis op2)) -> do
    let
      (unis1, known1) = Set.partition isUni (expandTypeOps op1)
      (unis2, known2) = Set.partition isUni (expandTypeOps op2)
      isUni (_ :< TypeUni _ _) = True
      isUni _                  = False
      coverable known unis = Set.null known || not (Set.null unis)
    return $ if coverable (known1 `Set.difference` known2) unis2 && coverable (known2 `Set.difference` known1) unis1 then skip else contradiction

  TypeIsEqIfAffine op1 op2 ty -> do
    affine <- isAffine ty
    case affine of
      No      -> return tautology
      Unknown -> return skip
      _       -> return $ subgoals [ Subgoal (a :< TypeIsEq op1 op2) ]

  TypeIsSub ty1' ty2'@(_ :< TypeApplyOp _ _) -> do
    let
      (op1, ty1) = splitTypeOp ty1'
      (op2, ty2) = splitTypeOp ty2'
    case (view value ty1, view value ty2) of
      (TypeUni Plain _, _) -> return skip
      (_, TypeUni Plain _) -> return skip
      _                    -> return $ subgoals [ Subgoal (a :< TypeIsEq ty1 ty2), Subgoal (a :< TypeIsSubIfAffine op1 op2 ty1) ]

  TypeIsSub _ (_ :< TypeUni Plain _) -> return skip

  TypeIsSub op1 op2 | isTypeOp op1 -> do
    if expandTypeOps op1 `Set.isSubsetOf` expandTypeOps op2
      then return tautology
      else return skip

  TypeIsSub ty1 ty2 -> return $ subgoals [ Subgoal (a :< TypeIsEq ty1 ty2) ]

  TypeIsSubIfAffine op1 op2 ty -> do
    affine <- isAffine ty
    case affine of
      No      -> return tautology
      Unknown -> return skip
      _       -> return $ subgoals [ Subgoal (a :< TypeIsSub op1 op2) ]

  TypeIsRef op -> do
    case isRef op of
      Yes     -> return tautology
      Unknown -> return skip
      _       -> return contradiction

  TypeIsValue (_ :< ty) -> case ty of
    TypeApplyOp op ty -> do
      affine <- isAffine ty
      case affine of
        Unknown  -> return skip
        No       -> error "unnormalized"
        _        -> return $ subgoals [ Subgoal (a :< TypeIsEq op (unsourced TypeIdentityOp)), Subgoal (a :< TypeIsValue ty) ]
    TypeVar Plain _ -> return contradiction
    TypeUni Plain _ -> return skip
    _               -> return tautology

  TypeIsRefFree ty refLabel
    | Set.null (typeUnis ty)
      -> if refLabel `Set.member` refLabels ty then return contradiction else return tautology
    | otherwise
      -> return skip

  TypeIsInstance Integral ty | disambiguate
    -> return $ subgoals [ Subgoal (a :< TypeIsEq ty (unsourced (TypeCon (mkName "I32")))) ]

  TypeIsInstance cls ty -> case view value ty of
    TypeApplyOp op ty -> do
      let
        instVal = unsourced (TypeIsInstance cls ty)
        instRef = unsourced (TypeIsInstance cls (unsourced (TypeApply (unsourced (TypeCon (mkName "Ref"))) ty)))
      affine <- isAffine ty
      case (isRef op, affine) of
        (No, _)         -> error "unnormalized"
        (_, No)         -> error "unnormalized"
        (_, Unknown)    -> return skip
        (Unknown, _)    -> return skip
        (Yes, Yes)      -> reduceTypeConInstance cls (mkName "Ref") [ty]
        (Yes, Variable) -> return $ subgoals [ Subgoal instRef, copy ty `Implies` instVal ]
        (Variable, _)   -> return $ subgoals [ Subgoal instRef, Subgoal instVal ]
    TypePair ty1 ty2 -> reduceTypeConInstance cls (mkName "Pair") [ty1, ty2]
    TypeFn ty1 ty2 -> reduceTypeConInstance cls (mkName "Fn") [ty1, ty2]
    TypeUnit -> reduceTypeConInstance cls (mkName "Unit") []
    TypeVar _ _ -> do
      -- A type variable has no instances except those assumed. However, Copy implies Clone and Drop (copying is a trivial clone, and discarding a copy is a trivial drop).
      affine <- isAffine ty
      case (cls, affine) of
        (Clone, No) -> return tautology
        (Drop, No)  -> return tautology
        _           -> return contradiction
    _ | Just (n, tys) <- unapplyTypeCon ty -> reduceTypeConInstance cls n tys
    _ -> return skip

  TypeIsIntegralOver (_ :< ty) n -> case ty of
    TypeCon c | c == mkName "I8"    -> checkBounds n (undefined :: I8)
    TypeCon c | c == mkName "I16"   -> checkBounds n (undefined :: I16)
    TypeCon c | c == mkName "I32"   -> checkBounds n (undefined :: I32)
    TypeCon c | c == mkName "I64"   -> checkBounds n (undefined :: I64)
    TypeCon c | c == mkName "ISize" -> checkBounds n (undefined :: ISize)
    TypeCon c | c == mkName "U8"    -> checkBounds n (undefined :: U8)
    TypeCon c | c == mkName "U16"   -> checkBounds n (undefined :: U16)
    TypeCon c | c == mkName "U32"   -> checkBounds n (undefined :: U32)
    TypeCon c | c == mkName "U64"   -> checkBounds n (undefined :: U64)
    TypeCon c | c == mkName "USize" -> checkBounds n (undefined :: USize)
    _                               -> return skip
    where
      checkBounds :: forall a. (Integral a, Bounded a) => Integer -> a -> TypeM (Reduction TypeM Typed)
      checkBounds n _ = if toInteger (minBound :: a) <= n && n <= toInteger (maxBound :: a) then return tautology else return contradiction

  _ -> return contradiction


  where
    reduceTypeConInstance :: TypeInstance -> Name -> [Annotated Typed Type] -> TypeM (Reduction TypeM Typed)
    reduceTypeConInstance cls name args = do
      l <- lift $ use (checkState . instanceEnv)
      let Just instances = Map.lookup name l
      case Map.lookup cls instances of
        Just resolver -> case resolver args of
          (_, IsInstance)          -> return tautology
          (_, IsInstanceOnlyIf cs) -> do
            cs <- traverse normalize cs
            -- The constraint is assumed while its subgoals are reduced, so that recursive data types are handled coinductively.
            return (subgoals [ (a :< constraint) `Implies` c | c <- cs ])
        Nothing -> return contradiction

    typeUnis :: forall a. IsTerm a => Annotated Typed a -> Set Name
    typeUnis = extract (embedMonoid f) where
      f (_ :< ty) = case ty of
        TypeUni _ n -> Set.singleton n
        _           -> Set.empty

    refLabels :: forall a. IsTerm a => Annotated Typed a -> Set Name
    refLabels = extract (embedMonoid f) where
      f (_ :< ty) = case ty of
        TypeRef n -> Set.singleton n
        _         -> Set.empty


-- Rewrite helpers
solved :: Resolver Typed -> TypeM (Reduction TypeM Typed)
solved resolve = solvedWithSubgoals resolve []

-- note: assumption is the subgoals are not affected by the solution
solvedWithSubgoals :: Resolver Typed -> [Subgoal Typed] -> TypeM (Reduction TypeM Typed)
solvedWithSubgoals resolve subgoals = do
  liftUpdate (checkState . typeState . varEnv) (traverse (second (normalize . sub resolve)))
  liftUpdate (checkState . typeState . conEnv) (traverse (normalize . sub resolve))
  return (Progress (Just (resolve, normalize)) subgoals)

are :: [(Name, Type Typed)] -> Resolver Typed
are ops = embedSub f where
  f (a :< x) = case x of
    TypeUni _ n -> case n `lookup` ops of { Just op -> Just (a :< op); Nothing -> Nothing }
    _           -> Nothing

is :: Name -> Type Typed -> Resolver Typed
is n ty = embedSub f where
  f (a :< x) = case x of
    TypeUni _ n' -> if n == n' then Just (a :< ty) else Nothing
    _            -> Nothing

-- TypeOp helpers
splitTypeOp :: Annotated Typed Type -> (Annotated Typed Type, Annotated Typed Type)
splitTypeOp ty = case view value ty of
  TypeApplyOp op ty -> (op, ty)
  _                 -> (unsourced TypeIdentityOp, ty)

expandTypeOps :: Annotated Typed Type -> Set (Annotated Typed Type)
expandTypeOps op = case view value op of
  TypeIdentityOp -> Set.empty
  TypeSetOp ops  -> ops
  _              -> Set.singleton op

contractTypeOps :: Set (Annotated Typed Type) -> Annotated Typed Type
contractTypeOps ops = case Set.toList ops of
  []   -> unsourced TypeIdentityOp
  [op] -> op
  _    -> unsourced (TypeSetOp ops) -- TODO source is lost

removeTypeOp :: Annotated Typed Type -> Annotated Typed Type -> Annotated Typed Type
removeTypeOp op1 op2  = contractTypeOps (expandTypeOps op1 `Set.difference` expandTypeOps op2)

-- Term normalizer (after a substitution is applied)
normalizeSet :: (Ord (Annotated Typed a), IsTerm a) => Set (Annotated Typed a) -> TypeM (Set (Annotated Typed a))
normalizeSet set = Set.fromList <$> traverse normalize (Set.toList set)

normalize :: Normalizer TypeM Typed
normalize (a :< x) = case typeof x of

  TypeT -> case x of

    TypeApplyOp op ty -> do
      op <- normalize op
      ty <- normalize ty
      case op of
        (_ :< TypeIdentityOp) -> return ty
        _ -> case ty of
          (_ :< TypeApplyOp op' ty') -> return $ (a :< TypeApplyOp (contractTypeOps (expandTypeOps op `Set.union` expandTypeOps op')) ty')
          _ -> do
            affine <- isAffine ty
            case affine of
              No -> return ty
              _  -> return (a :< TypeApplyOp op ty)

    TypeSetOp ops -> do
      ops <- traverse normalize (Set.toList ops)
      return $ (contractTypeOps . Set.unions . map expandTypeOps) ops

    _ -> continue

  _ -> continue

  where
    continue = recurse normalize (a :< x)


-- | Whether a type is affine (i.e. not copyable), given the current assumptions.
isAffine :: Annotated Typed Type -> TypeM Truth
isAffine ty = do
  env <- lift $ use (checkState . instanceEnv)
  assumptions' <- use (typeSolveLocal . assumptions)
  return (truthNot (resolveInstance env assumptions' Copy ty))


-- Check for undetermined unification variables, default them where possible
tryDefault :: IsTerm a => Annotated Typed a -> TypeM (Annotated Typed a)
tryDefault term = do

  -- TODO could just be a warning, and default to ()?
  let freeTys = deepTypeUnis (\f -> f == Plain || f == Value) term
  when (not (null freeTys)) $ let name = Set.elemAt 0 freeTys in
    lift $ throwAt (sourceOf name) $ "underdetermined type " <> pretty name

  let
    defaultRef name = do
      ref <- lift freshRef
      lift $ warnAt (sourceOf name) $ "underdetermined reference " <> pretty name <> ", defaulting to " <> pretty ref
      return (name, view value ref)

    defaultView name = do
      lift $ warnAt (sourceOf name) $ "underdetermined view " <> pretty name <> ", defaulting to " <> pretty (unsourced TypeIdentityOp :: Annotated Typed Type)
      return (name, TypeIdentityOp)

  defaultViews <- traverse defaultView (Set.toList (deepTypeUnis (== View) term))
  defaultRefs <- traverse defaultRef (Set.toList (deepTypeUnis (== Ref) term))

  let defaultTypeOps = defaultViews ++ defaultRefs

  case defaultTypeOps of
    [] -> return term
    _  -> do
      Progress (Just (resolve, normalize)) _ <- solved (are defaultTypeOps)
      (normalize . sub resolve) term

  where
    sourceOf :: Name -> Maybe Source
    sourceOf name = join $ listToMaybe [ src | (src, ty) <- typed, name `Set.member` deepTypeUnis (const True) ty ]

    typed :: [(Maybe Source, Annotated Typed Type)]
    typed = extract (\x -> embedMonoid expType x <> embedMonoid patType x) term where
      expType :: Annotated Typed Exp -> [(Maybe Source, Annotated Typed Type)]
      expType ((src, ty) :< _) = [(src, ty)]
      patType :: Annotated Typed Pat -> [(Maybe Source, Annotated Typed Type)]
      patType ((src, ty) :< _) = [(src, ty)]

    deepTypeUnis :: forall a. IsTerm a => (Flavor -> Bool) -> Annotated Typed a -> Set Name
    deepTypeUnis matchFlavor = deepExtract (embedMonoid f) where
      f (_ :< ty) = case ty of
        TypeUni f n -> if matchFlavor f then Set.singleton n else Set.empty
        _           -> Set.empty


-- When we encounter a polymorphic function with constraints, we should add the constraints to the assumption set when type checking the body.
-- However, since the solver acts globally, the best we can do is add the constraints to the global assumption set.
-- We need to be extra careful about the constraints introduced (to avoid unsatisfiable constraints which cause bad global deductions),
-- in particular we require all of the constraints to only include the bound type variables at their leaves.
--
-- We also "expand" the assumptions, e.g. if there is an instance C t => D t, the the assumption D t should also include C t.

assumeFromQType :: [Annotated Typed TypePat] -> [Annotated Typed TypeConstraint] -> TypeM ()
assumeFromQType boundVars constraints = mapM_ assumeConstraint constraints where

  assumeConstraint :: Annotated Typed TypeConstraint -> TypeM ()
  assumeConstraint constraint@((src, _) :< _) = do
    constraint <- normalize constraint
    let TypeIsInstance cls ty = view value constraint
    env <- lift $ use (checkState . instanceEnv)
    when (resolveInstance env Set.empty cls ty == Yes) $
      lift $ throwAt src ("redundant constraint: " <> written constraint)
    constraints <- expandConstraint Set.empty constraint
    typeSolveLocal . assumptions %= Set.union constraints

  -- | The constraint and those it implies, reading the instance rules backwards. A view variable distributes over the
  -- implied constraints, since it is either a reference (an instance outright) or the identity.
  expandConstraint :: Set (Annotated Typed TypeConstraint) -> Annotated Typed TypeConstraint -> TypeM (Set (Annotated Typed TypeConstraint))
  expandConstraint seen constraint
    | constraint `Set.member` seen = return seen
    | otherwise = do
        let TypeIsInstance cls ty = view value constraint
            (op, ty') = splitTypeOp ty
        implied <- case isRef op of
          Yes -> return []
          _   -> instanceConditions cls ty'
        implied <- traverse (\(a :< TypeIsInstance cls' t) -> normalize (a :< TypeIsInstance cls' (unsourced (TypeApplyOp op t)))) implied
        foldM expandConstraint (Set.insert constraint seen) implied

  -- | The constraints which must hold for the type to be an instance (none for a variable, or if there is no instance,
  -- which may yet be satisfied at the call site).
  instanceConditions :: TypeInstance -> Annotated Typed Type -> TypeM [Annotated Typed TypeConstraint]
  instanceConditions cls ty = case view value ty of
    TypePair ty1 ty2 -> conditions (mkName "Pair") [ty1, ty2]
    TypeFn ty1 ty2   -> conditions (mkName "Fn") [ty1, ty2]
    TypeUnit         -> conditions (mkName "Unit") []
    _ | Just (n, tys) <- unapplyTypeCon ty -> conditions n tys
    _                -> return []
    where
      conditions name args = do
        env <- lift $ use (checkState . instanceEnv)
        return $ case Map.lookup name env >>= Map.lookup cls of
          Just resolver | (_, IsInstanceOnlyIf cs) <- resolver args -> cs
          _                                                         -> []
