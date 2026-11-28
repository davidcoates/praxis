module Introspect
  ( TermT(..)
  , IsTerm(..)
  , recurse
  , typeof
  , embedSub
  , embedMonoid
  , sub
  , extract
  , cast
  ) where

import           Common
import           Stage
import           Term

import qualified Data.Set as Set (fromList, toList)


type TermAction f s t = forall a. IsTerm a => Annotated s a -> f (Annotated t a)

class IsTerm a where
  termT :: TermT a
  recurseTerm :: Applicative f => TermAction f s t -> a s -> f (a t)
  recurseAnnotation :: (Applicative f, IsTerm a, IsStage s) => StageT s -> TermT a -> TermAction f s s -> Annotation s a -> f (Annotation s a)

-- | The term at another stage, with its annotations dropped. Errors unless every annotation at the target stage is ().
cast :: forall t s a. (IsStage t, IsTerm a) => Annotated s a -> Annotated t a
cast ((src, _) :< term) = case (stageT :: StageT t, termT :: TermT a) of
  (KindedT, KindT)          -> recast ()
  (TypedT, TypeT)           -> recast ()
  (TypedT, QTypeT)          -> recast ()
  (TypedT, TypePatT)        -> recast ()
  (TypedT, TypeConstraintT) -> recast ()
  _                         -> error ("cast: unexpected term " ++ show (termT :: TermT a))
  where
    recast :: Annotation t a -> Annotated t a
    recast a = (src, a) :< runIdentity (recurseTerm (Identity . cast) term)

recurse :: forall a f s t. (Applicative f, IsTerm a, IsStage s) => TermAction f s s -> Annotated s a -> f (Annotated s a)
recurse f ((src, a) :< x) = (\a x -> (src, a) :< x) <$> recurseAnnotation (stageT :: StageT s) (termT :: TermT a) f a <*> recurseTerm f x

-- TODO Lit? Fixity?
data TermT a where
  -- | Operators
  OpT       :: TermT Op
  OpRulesT  :: TermT OpRules
  PrecT     :: TermT Prec
  -- | T0
  BindT     :: TermT Bind
  DataConT  :: TermT DataCon
  DeclT     :: TermT Decl
  DeclRecT  :: TermT DeclRec
  DeclTermT :: TermT DeclTerm
  DeclTypeT :: TermT DeclType
  ExpT      :: TermT Exp
  PatT      :: TermT Pat
  ProgramT  :: TermT Program
  StmtT     :: TermT Stmt
  TokT      :: TermT Tok
  -- | T1
  QTypeT          :: TermT QType
  TypeConstraintT :: TermT TypeConstraint
  TypeT           :: TermT Type
  TypePatT        :: TermT TypePat
  -- | T2
  KindT           :: TermT Kind
  KindConstraintT :: TermT KindConstraint
  -- | Solver
  TypeRequirementT :: TermT (Requirement TypeConstraint)
  KindRequirementT :: TermT (Requirement KindConstraint)

deriving instance Show (TermT a)

typeof :: forall a s. IsTerm a => (a s) -> TermT a
typeof _ = termT :: TermT a

switch :: forall a b c. (IsTerm a, IsTerm b) => TermT a -> TermT b -> ((a ~ b) => c) -> c -> c
switch a b eq neq = case (a, b) of
  -- | Operators
  (OpT, OpT)                           -> eq
  (OpRulesT, OpRulesT)                 -> eq
  (PrecT, PrecT)                       -> eq
  -- | T0
  (BindT, BindT)                       -> eq
  (DataConT, DataConT)                 -> eq
  (DeclT, DeclT)                       -> eq
  (DeclRecT, DeclRecT)                 -> eq
  (DeclTermT, DeclTermT)               -> eq
  (DeclTypeT, DeclTypeT)               -> eq
  (ExpT, ExpT)                         -> eq
  (PatT, PatT)                         -> eq
  (ProgramT, ProgramT)                 -> eq
  (StmtT, StmtT)                       -> eq
  (TokT, TokT)                         -> eq
  -- | T1
  (QTypeT, QTypeT)                     -> eq
  (TypeConstraintT, TypeConstraintT)   -> eq
  (TypeT, TypeT)                       -> eq
  (TypePatT, TypePatT)                 -> eq
  -- | T2
  (KindT, KindT)                       -> eq
  (KindConstraintT, KindConstraintT)   -> eq
  -- | Solver
  (TypeRequirementT, TypeRequirementT) -> eq
  (KindRequirementT, KindRequirementT) -> eq
  -- |
  _                                    -> neq


sub :: forall a s. (IsTerm a, IsStage s) => (forall b. IsTerm b => Annotated s b -> Maybe (Annotated s b)) -> Annotated s a -> Annotated s a
sub f x = case f x of
  Just y  -> y
  Nothing -> runIdentity $ recurse (Identity . sub f) x

extract :: forall m a s. (Monoid m, IsTerm a, IsStage s) => (forall b. IsTerm b => Annotated s b -> m) -> Annotated s a -> m
extract f x = f x <> (getConst $ recurse (Const . extract f) x)

embedSub :: forall a s. (IsTerm a, IsStage s) => (Annotated s a -> Maybe (Annotated s a)) -> (forall b. IsTerm b => Annotated s b -> Maybe (Annotated s b))
embedSub f x = transferM f x where
  transferM :: forall f a b s. (IsTerm a, IsTerm b, IsStage s) => (Annotated s a -> Maybe (Annotated s a)) -> Annotated s b -> Maybe (Annotated s b)
  transferM f x = switch (termT :: TermT a) (termT :: TermT b) (f x) Nothing

embedMonoid :: forall a b s. (Monoid b, IsTerm a, IsStage s) => (Annotated s a -> b) -> (forall a. IsTerm a => Annotated s a -> b)
embedMonoid f x = getConst $ transferA (Const . f) x where
  transferA :: forall f a b s. (Applicative f, IsTerm a, IsTerm b, IsStage s) => (Annotated s a -> f (Annotated s a)) -> Annotated s b -> f (Annotated s b)
  transferA f x = switch (termT :: TermT a) (termT :: TermT b) (f x) (pure x)


-- Implementations below here

-- TODO use template haskell to generate recurseTerm

trivial :: Applicative f => () -> f ()
trivial () = pure ()

-- | Operators

instance IsTerm Op where
  termT = OpT
  recurseAnnotation _ _ _ = trivial
  recurseTerm _ = \case
    Op ns -> pure (Op ns)

instance IsTerm OpRules where
  termT = OpRulesT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    OpRules rs -> OpRules <$> traverse (\case { Left assoc -> Left <$> pure assoc; Right precs -> Right <$> traverse f precs }) rs

instance IsTerm Prec where
  termT = PrecT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    Prec ord op -> Prec ord <$> f op

-- | T0

instance IsTerm Bind where
  termT = BindT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    Bind a b -> Bind <$> f a <*> f b

instance IsTerm DataCon where
  termT = DataConT
  recurseAnnotation s _ f = case s of
    BareT   -> trivial
    KindedT -> trivial
    TypedT  -> f
  recurseTerm f = \case
    DataCon n t -> DataCon n <$> traverse f t

instance IsTerm Decl where
  termT = DeclT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    DeclRec ds  -> DeclRec <$> traverse f ds
    DeclSugar x -> DeclSugar <$> case x of
      DeclOp o d rs -> DeclOp <$> f o <*> pure d <*> f rs
      DeclSyn n t   -> DeclSyn n <$> f t
    DeclTerm d  -> DeclTerm <$> f d
    DeclType d  -> DeclType <$> f d

instance IsTerm DeclRec where
  termT = DeclRecT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    DeclRecType d         -> DeclRecType <$> f d
    DeclRecTerm d         -> DeclRecTerm <$> f d

instance IsTerm DeclTerm where
  termT = DeclTermT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    DeclTermVar n t e -> DeclTermVar n <$> traverse f t <*> f e
    DeclTermSugar x   -> DeclTermSugar <$> case x of
      DeclTermDef n ps e -> DeclTermDef n <$> traverse f ps <*> f e
      DeclTermSig n t    -> DeclTermSig n <$> f t

instance IsTerm DeclType where
  termT = DeclTypeT
  recurseAnnotation s _ f = case s of
    BareT   -> trivial
    KindedT -> f
    TypedT  -> trivial
  recurseTerm f = \case
    DeclTypeData m n t as      -> DeclTypeData m n <$> traverse f t <*> traverse f as
    DeclTypeDataSugar m n t as -> DeclTypeDataSugar m n <$> traverse f t <*> traverse f as


pair :: (IsTerm a, IsTerm b) => Applicative f => TermAction f s t -> (Annotated s a, Annotated s b) -> f (Annotated t a, Annotated t b)
pair f (a, b) = (,) <$> f a <*> f b

pairs :: (IsTerm a, IsTerm b) => Applicative f => TermAction f s t -> [(Annotated s a, Annotated s b)] -> f [(Annotated t a, Annotated t b)]
pairs f = traverse (pair f)

instance IsTerm Exp where
  termT = ExpT
  recurseAnnotation s _ f = case s of
    BareT   -> trivial
    KindedT -> trivial
    TypedT  -> f
  recurseTerm f = \case
    Apply a b          -> Apply <$> f a <*> f b
    Case a as          -> Case <$> f a <*> pairs f as
    Closure cs n       -> Closure <$> traverse (second f) cs <*> pure n
    Con n              -> pure (Con n)
    Defer a b          -> Defer <$> f a <*> f b
    If a b c           -> If <$> f a <*> f b <*> f c
    Inbuilt i ts       -> Inbuilt i <$> traverse f ts
    Lambda a b         -> Lambda <$> f a <*> f b
    Let a b            -> Let <$> f a <*> f b
    Lit l              -> pure (Lit l)
    Read n a           -> Read n <$> f a
    Pair a b           -> Pair <$> f a <*> f b
    Seq a b            -> Seq <$> f a <*> f b
    Sig e t            -> Sig <$> f e <*> f t
    SpecializeCon n xs -> SpecializeCon n <$> pairs f xs
    SpecializeVar n xs -> SpecializeVar n <$> pairs f xs
    Sugar x            -> Sugar <$> case x of
      Cases as  -> Cases <$> pairs f as
      Do ss     -> Do <$> traverse f ss
      Mixfix ts -> Mixfix <$> traverse f ts
      VarRef n  -> pure (VarRef n)
    Switch as          -> Switch <$> pairs f as
    Unit               -> pure Unit
    Var n              -> pure (Var n)
    Where a bs         -> Where <$> f a <*> traverse f bs

instance IsTerm Pat where
  termT = PatT
  recurseAnnotation s _ f = case s of
    BareT   -> trivial
    KindedT -> trivial
    TypedT  -> f
  recurseTerm f = \case
    PatAt n a   -> PatAt n <$> f a
    PatData n p -> PatData n <$> traverse f p
    PatHole     -> pure PatHole
    PatLit l    -> pure (PatLit l)
    PatPair a b -> PatPair <$> f a <*> f b
    PatUnit     -> pure PatUnit
    PatVar n    -> pure (PatVar n)

instance IsTerm Program where
  termT = ProgramT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    Program ds -> Program <$> traverse f ds

instance IsTerm Stmt where
  termT = StmtT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    StmtBind b -> StmtBind <$> f b
    StmtExp e  -> StmtExp <$> f e

instance IsTerm Tok where
  termT = TokT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    TokExp e -> TokExp <$> f e
    TokOp o  -> pure (TokOp o)

-- | T1

instance IsTerm QType where
  termT = QTypeT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    Poly vs cs t -> Poly <$> traverse f vs <*> traverse f cs <*> f t
    Mono t         -> Mono <$> f t

instance IsTerm TypeConstraint where
  termT = TypeConstraintT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    TypeIsEq a b            -> TypeIsEq <$> f a <*> f b
    TypeIsEqIfAffine a b t  -> TypeIsEqIfAffine <$> f a <*> f b <*> f t
    TypeIsInstance cls t    -> TypeIsInstance cls <$> f t
    TypeIsIntegralOver t n  -> TypeIsIntegralOver <$> f t <*> pure n
    TypeIsRef t             -> TypeIsRef <$> f t
    TypeIsRefFree t n       -> TypeIsRefFree <$> f t <*> pure n
    TypeIsSub a b           -> TypeIsSub <$> f a <*> f b
    TypeIsSubIfAffine a b t -> TypeIsSubIfAffine <$> f a <*> f b <*> f t
    TypeIsValue t           -> TypeIsValue <$> f t

instance IsTerm Type where
  termT = TypeT
  recurseAnnotation s _ f = case s of
    BareT   -> trivial
    KindedT -> f
    TypedT  -> trivial
  recurseTerm f = \case
    TypeApply a b   -> TypeApply <$> f a <*> f b
    TypeApplyOp a b -> TypeApplyOp <$> f a <*> f b
    TypeCon n       -> pure (TypeCon n)
    TypeFn a b      -> TypeFn <$> f a <*> f b
    TypeIdentityOp  -> pure TypeIdentityOp
    TypePair a b    -> TypePair <$> f a <*> f b
    TypeRef n       -> pure (TypeRef n)
    TypeSetOp os    -> TypeSetOp . Set.fromList <$> traverse f (Set.toList os)
    TypeUni f n     -> pure (TypeUni f n)
    TypeUnit        -> pure TypeUnit
    TypeVar f n     -> pure (TypeVar f n)

instance IsTerm TypePat where
  termT = TypePatT
  recurseAnnotation s _ f = case s of
    BareT   -> trivial
    KindedT -> f
    TypedT  -> trivial
  recurseTerm _ = \case
    TypePatVar f n -> pure (TypePatVar f n)

-- | T2

instance IsTerm Kind where
  termT = KindT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    KindFn a b     -> KindFn <$> f a <*> f b
    KindRef        -> pure KindRef
    KindType       -> pure KindType
    KindUni n      -> pure (KindUni n)
    KindView       -> pure KindView

instance IsTerm KindConstraint where
  termT = KindConstraintT
  recurseAnnotation _ _ _ = trivial
  recurseTerm f = \case
    KindIsEq k l  -> KindIsEq <$> f k <*> f l
    KindIsPlain k -> KindIsPlain <$> f k
    KindIsSub k l -> KindIsSub <$> f k <*> f l

-- | Solver

instance IsTerm (Requirement TypeConstraint) where
  termT = TypeRequirementT
  recurseAnnotation _ _ _ = pure
  recurseTerm f = \case
    Requirement c -> Requirement <$> f c

instance IsTerm (Requirement KindConstraint) where
  termT = KindRequirementT
  recurseAnnotation _ _ _ = pure
  recurseTerm f = \case
    Requirement c -> Requirement <$> f c
