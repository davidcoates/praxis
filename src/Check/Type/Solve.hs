{-# LANGUAGE ImpredicativeTypes #-}

module Check.Type.Solve
  ( assuming
  , run
  , normalize
  , staticRef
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

import           Control.Monad       (foldM, join, (>=>))
import qualified Data.Map.Strict     as Map
import           Data.Maybe          (listToMaybe)
import           Data.Monoid         (Any (..))
import           Data.Set            (Set)
import qualified Data.Set            as Set


-- | Apply a TypeM transformation to a field in PraxisState.
liftUpdate :: Lens' PraxisState a -> (a -> TypeM a) -> TypeM ()
liftUpdate l f = lift (use l) >>= f >>= lift . (l .=)

run :: IsTerm a => Typed a -> TypeM (Typed a)
run term = do
  resolve <- solve typeSolveLocal reduce
  rewriteEnvs resolve
  term <- normalize (sub resolve term)
  tryDefault term

assertNormalized :: (IsTerm a, Eq (a TypedS))  => Typed a -> TypeM ()
assertNormalized term = do
  term' <- normalize term
  when (term /= term') $ lift $ throw ("unnormalized: " <> pretty term <> " vs " <> pretty term')
  return ()

reduce :: Disambiguating (Reducer TypeM TypedS)
reduce disambiguate (a :< constraint) = assertNormalized (a :< constraint) >> case constraint of

  TypeIsEq ty1 ty2 | ty1 == ty2 -> return tautology

  TypeIsEq (_ :< TypeUni Value x) ty
    | x `Set.member` typeUnis (const True) ty -> return contradiction
    | otherwise                  -> solvedWithSubgoals (x `is` view value ty) [ Subgoal (a :< TypeIsValue ty) ]

  TypeIsEq op1 op2@(_ :< TypeUni Value _) -> return $ subgoals [ Subgoal (a :< TypeIsEq op2 op1) ] -- handled by the above case

  TypeIsEq (_ :< TypeUni Plain x) ty
    | x `Set.member` typeUnis (const True) ty -> return contradiction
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

  TypeIsEq op1 op2 | isTypeOp op1, not (Set.null (typeUnis (const True) op1 <> typeUnis (const True) op2)) -> do
    let
      (unis1, known1) = Set.partition isUni (expandTypeOps op1)
      (unis2, known2) = Set.partition isUni (expandTypeOps op2)
      isUni (_ :< TypeUni _ _) = True
      isUni _                  = False
      coverable known unis = Set.null known || not (Set.null unis)
      -- When nothing else constrains the unknowns, choose the fewest members: they cover what is missing and no more.
      minimal unis known other
        | not (known `Set.isSubsetOf` other) = Nothing
        | otherwise = case [ n | (_ :< TypeUni View n) <- Set.toList unis ] of
            ns | length ns /= Set.size unis -> Nothing
            ns | Set.null missing -> Just [ (n, TypeIdentityOp) | n <- ns ]
            [n] -> Just [ (n, view value (contractTypeOps missing)) ]
            _ -> Nothing
        where missing = other `Set.difference` known
    if not (coverable (known1 `Set.difference` known2) unis2 && coverable (known2 `Set.difference` known1) unis1)
      then return contradiction
      else case (disambiguate, Set.null unis1, Set.null unis2) of
        (True, True, False) | Just ops <- minimal unis2 known2 known1 -> solved (are ops)
        (True, False, True) | Just ops <- minimal unis1 known1 known2 -> solved (are ops)
        _ -> return skip

  TypeIsEqIfAffine op1 op2 ty -> do
    affine <- isAffine ty
    case affine of
      No      -> return tautology
      Unknown -> return skip
      _       -> return $ subgoals [ Subgoal (a :< TypeIsEq op1 op2) ]

  TypeIsSub ty1 ty2 | rigid ty1 || rigid ty2 -> return $ subgoals [ Subgoal (a :< TypeIsEq ty1 ty2) ]
    where
      -- Only a type operator can widen, so a type without one is a subtype of itself alone.
      rigid ty = Set.null (typeUnis (const True) ty) && not (getAny (extract (embedMonoid isOp) ty))
      isOp :: Typed Type -> Any
      isOp ty = Any (isTypeOp ty)

  TypeIsSub ty1' ty2'@(_ :< TypeApplyOp _ _) -> do
    let
      (op1, ty1) = splitTypeOp ty1'
      (op2, ty2) = splitTypeOp ty2'
    case (view value ty1, view value ty2) of
      (TypeUni Plain _, _) | not disambiguate -> return skip
      (_, TypeUni Plain _) | not disambiguate -> return skip
      _                    -> return $ subgoals [ Subgoal (a :< TypeIsEq ty1 ty2), Subgoal (a :< TypeIsSubIfAffine op1 op2 ty1) ]

  TypeIsSub ty1 ty2@(_ :< TypeUni Plain _)
    | disambiguate -> return $ subgoals [ Subgoal (a :< TypeIsEq ty1 ty2) ]
    | otherwise    -> return skip

  TypeIsSub (_ :< TypePair ty1 ty2) (_ :< TypePair ty3 ty4) -> return $ subgoals [ Subgoal (a :< TypeIsSub ty1 ty3), Subgoal (a :< TypeIsSub ty2 ty4) ]

  TypeIsSub op1 op2
    | isTypeOp op1, isRef op1 == Yes
    , [_ :< TypeUni _ n] <- filter isUni (Set.toList (expandTypeOps op2))
    , missing <- expandTypeOps op1 `Set.difference` expandTypeOps op2
    , not (Set.null missing) -> do
      -- The union of the lower bounds is not known yet, so leave a fresh unknown for the bounds still to come.
      tail <- lift (freshTypeUni View)
      solved (n `is` view value (contractTypeOps (Set.insert tail missing)))
    where
      isUni (_ :< TypeUni _ _) = True
      isUni _                  = False

  TypeIsSub op1 op2 | isTypeOp op1 -> do
    let ops1 = expandTypeOps op1
        ops2 = expandTypeOps op2
        lowerViewUnis = [ n | (_ :< TypeUni View n) <- Set.toList ops1 ]
        -- A guess does not discharge the constraint, which is checked again under it.
        guessIdentity = solvedWithSubgoals (are [ (n, TypeIdentityOp) | n <- lowerViewUnis ]) [ Subgoal (a :< TypeIsSub op1 op2) ]
    -- Widening a value or a view would give a reference that no read created.
    if ops1 == ops2 then return tautology
      else case isRef op1 of
        Yes | ops1 `Set.isSubsetOf` ops2                -> return tautology
            | disambiguate, not (null lowerViewUnis) -> guessIdentity
            | Set.null (typeUnis (const True) op1), Set.null (typeUnis (const True) op2) -> return contradiction
            | otherwise                                -> return skip
        Unknown | disambiguate, isRef op2 == Yes -> return $ subgoals [ Subgoal (a :< TypeIsEq op1 op2) ]
                | disambiguate                   -> guessIdentity
                | otherwise                      -> return skip
        _ -> return $ subgoals [ Subgoal (a :< TypeIsEq op1 op2) ]

  TypeIsSub ty1 ty2 -> return $ subgoals [ Subgoal (a :< TypeIsEq ty1 ty2) ]

  TypeIsSubIfAffine op1 op2 ty -> do
    affine <- isAffine ty
    let views = Set.toList (extract (embedMonoid appliedView) ty)
        appliedView :: Typed Type -> Set Name
        appliedView (_ :< TypeApplyOp (_ :< TypeUni View n) _) = Set.singleton n
        appliedView _                                          = Set.empty
    case affine of
      No      -> return tautology
      -- A value never widens to a reference, so ty must be Copy, which it is if each view applied in it is a reference.
      Unknown | disambiguate, isRef op1 == No, isRef op2 == Yes, not (null views)
              -> solvedWithSubgoals (are [ (n, view value staticRef) | n <- views ]) [ Subgoal (a :< TypeIsSubIfAffine op1 op2 ty) ]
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
    | Set.null (typeUnis (const True) ty)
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
      checkBounds :: forall a. (Integral a, Bounded a) => Integer -> a -> TypeM (Reduction TypeM TypedS)
      checkBounds n _ = if toInteger (minBound :: a) <= n && n <= toInteger (maxBound :: a) then return tautology else return contradiction

  _ -> return contradiction


  where
    reduceTypeConInstance :: TypeInstance -> Name -> [Typed Type] -> TypeM (Reduction TypeM TypedS)
    reduceTypeConInstance cls name args = do
      l <- lift $ use (checkState . instanceEnv)
      let Just instances = Map.lookup name l
      case Map.lookup cls instances of
        Just resolver -> case resolver args of
          IsInstance          -> return tautology
          IsInstanceOnlyIf cs -> do
            cs <- traverse normalize cs
            -- The constraint is assumed while its subgoals are reduced, so that recursive data types are handled coinductively.
            return (subgoals [ (a :< constraint) `Implies` c | c <- cs ])
        Nothing -> return contradiction

    refLabels :: forall a. IsTerm a => Typed a -> Set Name
    refLabels = extract (embedMonoid f) where
      f (_ :< ty) = case ty of
        TypeRef n -> Set.singleton n
        _         -> Set.empty


-- Rewrite helpers
solved :: Resolver TypedS -> TypeM (Reduction TypeM TypedS)
solved resolve = solvedWithSubgoals resolve []

-- note: assumption is the subgoals are not affected by the solution
solvedWithSubgoals :: Resolver TypedS -> [Subgoal TypedS] -> TypeM (Reduction TypeM TypedS)
solvedWithSubgoals resolve subgoals = return (Progress (Just (resolve, normalize)) subgoals)

rewriteEnvs :: Resolver TypedS -> TypeM ()
rewriteEnvs resolve = do
  liftUpdate (checkState . typeState . varEnv) (traverse (second (normalize . sub resolve)))
  liftUpdate (checkState . typeState . conEnv) (traverse (normalize . sub resolve))

are :: [(Name, Type TypedS)] -> Resolver TypedS
are ops = embedSub f where
  f (a :< x) = case x of
    TypeUni _ n -> case n `lookup` ops of { Just op -> Just (a :< op); Nothing -> Nothing }
    _           -> Nothing

is :: Name -> Type TypedS -> Resolver TypedS
is n ty = embedSub f where
  f (a :< x) = case x of
    TypeUni _ n' -> if n == n' then Just (a :< ty) else Nothing
    _            -> Nothing

-- TypeOp helpers
splitTypeOp :: Typed Type -> (Typed Type, Typed Type)
splitTypeOp ty = case view value ty of
  TypeApplyOp op ty -> (op, ty)
  _                 -> (unsourced TypeIdentityOp, ty)

-- | The lifetime that never ends, of globals and string literals.
staticRef :: Typed Type
staticRef = unsourced (TypeRef (mkName "'static"))

expandTypeOps :: Typed Type -> Set (Typed Type)
expandTypeOps op = case view value op of
  TypeIdentityOp -> Set.empty
  TypeSetOp ops  -> ops
  _              -> Set.singleton op

contractTypeOps :: Set (Typed Type) -> Typed Type
contractTypeOps ops = case Set.toList ops of
  []   -> unsourced TypeIdentityOp
  [op] -> op
  _    -> unsourced (TypeSetOp ops) -- TODO source is lost

removeTypeOp :: Typed Type -> Typed Type -> Typed Type
removeTypeOp op1 op2  = contractTypeOps (expandTypeOps op1 `Set.difference` expandTypeOps op2)

-- Term normalizer (after a substitution is applied)
normalize :: Normalizer TypeM TypedS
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

  QTypeT -> case x of

    Poly vs cs ty -> do
      cs <- traverse normalize cs
      ty <- assuming cs (normalize ty)
      return (a :< Poly vs cs ty)

    _ -> continue

  DeclTermT -> case x of

    DeclTermVar name (Just sig@(_ :< Poly _ _ _)) exp -> do
      sig@(_ :< Poly _ cs _) <- normalize sig
      exp <- assuming cs (normalize exp)
      return (a :< DeclTermVar name (Just sig) exp)

    _ -> continue

  _ -> continue

  where
    continue = recurse normalize (a :< x)


-- | Whether a type is affine (i.e. not copyable), given the current assumptions.
isAffine :: Typed Type -> TypeM Truth
isAffine ty = do
  env <- lift $ use (checkState . instanceEnv)
  assumptions' <- use (typeSolveLocal . assumptions)
  return (truthNot (resolveInstance env assumptions' Copy ty))


typeUnis :: forall a. IsTerm a => (Flavor -> Bool) -> Typed a -> Set Name
typeUnis matchFlavor = extract (embedMonoid f) where
  f (_ :< ty) = case ty of
    TypeUni f n -> if matchFlavor f then Set.singleton n else Set.empty
    _           -> Set.empty

-- Check for undetermined unification variables, default them where possible
tryDefault :: IsTerm a => Typed a -> TypeM (Typed a)
tryDefault term = do

  -- TODO could just be a warning, and default to ()?
  let freeTys = typeUnis (\f -> f == Plain || f == Value) term
  when (not (null freeTys)) $ let name = Set.elemAt 0 freeTys in
    lift $ throwAt (sourceOf name) $ "underdetermined type " <> pretty name

  let
    defaultRef name = do
      ref <- lift freshRef
      lift $ warnAt (sourceOf name) $ "underdetermined reference " <> pretty name <> ", defaulting to " <> pretty ref
      return (name, view value ref)

    defaultView name = do
      -- Defaulting a view unknown to @ chooses between a value and a reference, unless it only occurs in sets that hold a reference.
      when (Map.lookup name (occurrences viewUni) /= Map.lookup name (occurrences refSetMember)) $
        lift $ warnAt (sourceOf name) $ "underdetermined view " <> pretty name <> ", defaulting to " <> pretty (unsourced TypeIdentityOp :: Typed Type)
      return (name, TypeIdentityOp)

  defaultViews <- traverse defaultView (Set.toList (typeUnis (== View) term))
  defaultRefs <- traverse defaultRef (Set.toList (typeUnis (== Ref) term))

  let defaultTypeOps = defaultViews ++ defaultRefs

  case defaultTypeOps of
    [] -> return term
    _  -> do
      let resolve :: Resolver TypedS
          resolve = are defaultTypeOps
      rewriteEnvs resolve
      normalize (sub resolve term)

  where
    occurrences :: (Typed Type -> [Name]) -> Map.Map Name Int
    occurrences f = Map.fromListWith (+) [ (n, 1) | n <- extract (embedMonoid f) term ]

    viewUni :: Typed Type -> [Name]
    viewUni (_ :< TypeUni View n) = [n]
    viewUni _                     = []

    refSetMember :: Typed Type -> [Name]
    refSetMember op@(_ :< TypeSetOp ops) | isRef op == Yes = concatMap viewUni (Set.toList ops)
    refSetMember _ = []

    sourceOf :: Name -> Maybe Source
    sourceOf name = join $ listToMaybe [ src | (src, ty) <- typed, name `Set.member` typeUnis (const True) ty ]

    typed :: [(Maybe Source, Typed Type)]
    typed = extract (\x -> embedMonoid expType x <> embedMonoid patType x) term where
      expType :: Typed Exp -> [(Maybe Source, Typed Type)]
      expType ((src, ty) :< _) = [(src, ty)]
      patType :: Typed Pat -> [(Maybe Source, Typed Type)]
      patType ((src, ty) :< _) = [(src, ty)]


-- | Runs with the constraints, and those they imply, added to the assumptions in scope: under an instance C t => D t,
-- the constraint D t also gives C t.
assuming :: [Typed TypeConstraint] -> TypeM a -> TypeM a
assuming constraints body = do
  implied <- Set.unions <$> traverse (normalize >=> expandConstraint Set.empty) constraints
  saveOver (typeSolveLocal . assumptions) (Set.union implied) body
  where

  -- | The constraint and those it implies, reading the instance rules backwards. A view variable distributes over the
  -- implied constraints, since it is either a reference (an instance outright) or the identity.
  expandConstraint :: Set (Typed TypeConstraint) -> Typed TypeConstraint -> TypeM (Set (Typed TypeConstraint))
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
  instanceConditions :: TypeInstance -> Typed Type -> TypeM [Typed TypeConstraint]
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
          Just resolver | IsInstanceOnlyIf cs <- resolver args -> cs
          _                                                    -> []
