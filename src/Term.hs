{-# LANGUAGE UndecidableInstances #-}

module Term
  -- | Operators
  ( Assoc(..)
  , Op(..)
  , OpRules(..)
  , Prec(..)

  -- | T0
  , Bind(..)
  , DataCon(..)
  , DataMode(..)
  , Decl(..)
  , DeclRec(..)
  , DeclSugar(..)
  , DeclTerm(..)
  , DeclTermSugar(..)
  , DeclType(..)
  , Exp(..)
  , ExpSugar(..)
  , Inbuilt(..)
  , Lit(..)
  , Pat(..)
  , Program(..)
  , Substitution
  , Stmt(..)
  , Tok(..)

  -- | T1
  , Flavor(..)
  , QType(..)
  , TypeConstraint(..)
  , Type(..)
  , TypeInstance(..)
  , TypePat(..)

  -- | T2
  , Kind(..)
  , KindConstraint(..)

  -- | Solver
  , Requirement(..)
  , TypeReason(..)
  , KindReason(..)

  , Annotation
  , Annotated
  , source
  , annotation
  , unsourced
  , written

  , isTypeOp
  ) where

import           Common
import           Stage

import           Data.Set (Set)


-- * OPERATORS *

data Assoc = AssocLeft | AssocRight
  deriving (Eq, Ord)

data Op (s :: Stage) = Op [Maybe Name] -- TDO qualification over this
  deriving (Eq, Ord)

data OpRules (s :: Stage) = OpRules [Either Assoc [Annotated s Prec]]
  deriving (Eq, Ord)

data Prec (s :: Stage) = Prec Ordering (Annotated s Op)
  deriving (Eq, Ord)


-- * DECLARATIONS & EXPRESSIONS *

data Bind (s :: Stage) = Bind (Annotated s Pat) (Annotated s Exp)
  deriving (Eq, Ord)

data DataCon (s :: Stage) = DataCon Name (Maybe (Annotated s Type))
  deriving (Eq, Ord)

data DataMode = DataUnboxed | DataBoxed
  deriving (Eq, Ord)

data Decl (s :: Stage)
  = DeclRec [Annotated s DeclRec]
  | DeclSugar (DeclSugar s)
  | DeclTerm (Annotated s DeclTerm)
  | DeclType (Annotated s DeclType)
  deriving (Eq, Ord)

data DeclSugar (s :: Stage)
  = DeclOp (Annotated s Op) Name (Annotated s OpRules)
  | DeclSyn Name (Annotated s Type)
  deriving (Eq, Ord)

data DeclRec (s :: Stage)
  = DeclRecTerm (Annotated s DeclTerm)
  | DeclRecType (Annotated s DeclType)
  deriving (Eq, Ord)

data DeclType (s :: Stage)
  = DeclTypeData DataMode Name [Annotated s TypePat] [Annotated s DataCon]
  | DeclTypeDataSugar (Maybe DataMode) Name [Annotated s TypePat] [Annotated s DataCon]
  deriving  (Eq, Ord)

data DeclTerm (s :: Stage)
  = DeclTermVar Name (Maybe (Annotated s QType)) (Annotated s Exp)
  | DeclTermSugar (DeclTermSugar s)
  deriving (Eq, Ord)

data DeclTermSugar (s :: Stage)
  = DeclTermDef Name [Annotated s Pat] (Annotated s Exp)
  | DeclTermSig Name (Annotated s QType)
  deriving (Eq, Ord)

-- TODO constraints
type Substitution (s :: Stage) = [(Annotated s TypePat, Annotated s Type)]

data Inbuilt
  = InbuiltAdd | InbuiltSubtract | InbuiltMultiply | InbuiltNegate
  | InbuiltGetInt | InbuiltPutInt | InbuiltGetStr | InbuiltPutStr | InbuiltPutStrLn
  | InbuiltCompose | InbuiltPrint | InbuiltNewArray | InbuiltAtArray | InbuiltLenArray | InbuiltSetArray
  | InbuiltNot | InbuiltOr | InbuiltAnd
  | InbuiltEq | InbuiltNeq | InbuiltLt | InbuiltGt | InbuiltLte | InbuiltGte
  | InbuiltCopy | InbuiltDrop
  deriving (Eq, Ord)

instance Show Inbuilt where
  show = \case
    InbuiltAdd      -> "add"
    InbuiltSubtract -> "subtract"
    InbuiltMultiply -> "multiply"
    InbuiltNegate   -> "negate"
    InbuiltGetInt   -> "get_int"
    InbuiltPutInt   -> "put_int"
    InbuiltGetStr   -> "get_str"
    InbuiltPutStr   -> "put_str"
    InbuiltPutStrLn -> "put_str_ln"
    InbuiltCompose  -> "compose"
    InbuiltPrint    -> "print"
    InbuiltNewArray -> "new_array"
    InbuiltAtArray  -> "at_array"
    InbuiltLenArray -> "len_array"
    InbuiltSetArray -> "set_array"
    InbuiltNot      -> "not"
    InbuiltOr       -> "or"
    InbuiltAnd      -> "and"
    InbuiltEq       -> "eq"
    InbuiltNeq      -> "neq"
    InbuiltLt       -> "lt"
    InbuiltGt       -> "gt"
    InbuiltLte      -> "lte"
    InbuiltGte      -> "gte"
    InbuiltCopy     -> "copy"
    InbuiltDrop  -> "drop"

data Exp (s :: Stage)
  = Apply (Annotated s Exp) (Annotated s Exp)
  | Case (Annotated s Exp) [(Annotated s Pat, Annotated s Exp)]
  | Closure [(Name, Annotated s Type)] Name
  | Con Name
  | Defer (Annotated s Exp) (Annotated s Exp)
  | If (Annotated s Exp) (Annotated s Exp) (Annotated s Exp)
  | Inbuilt Inbuilt [Annotated s Type]
  | Lambda (Annotated s Pat) (Annotated s Exp)
  | Let (Annotated s Bind) (Annotated s Exp)
  | Lit Lit
  | Read Name (Annotated s Exp)
  | Pair (Annotated s Exp) (Annotated s Exp)
  | Seq (Annotated s Exp) (Annotated s Exp)
  | Sig (Annotated s Exp) (Annotated s Type)
  | SpecializeCon Name (Substitution s)
  | SpecializeVar Name (Substitution s)
  | Sugar (ExpSugar s)
  | Switch [(Annotated s Exp, Annotated s Exp)]
  | Unit
  | Var Name
  | Where (Annotated s Exp) [Annotated s DeclTerm]
  deriving (Eq, Ord)

data ExpSugar (s :: Stage)
  = Cases [(Annotated s Pat, Annotated s Exp)]
  | Do [Annotated s Stmt]
  | Mixfix [Annotated s Tok]
  | VarRef Name
  deriving (Eq, Ord)

-- TODO: Array literals?
data Lit
  = Bool Bool
  | Char Char
  | Integer Integer
  | String String
  deriving (Eq, Ord)

-- TODO remove?
instance Show Lit where
  show = \case
    Bool b    -> show b
    Char c    -> show c
    Integer i -> show i
    String s  -> show s

data Pat (s :: Stage)
  = PatAt Name (Annotated s Pat)
  | PatData Name (Maybe (Annotated s Pat))
  | PatHole
  | PatLit Lit
  | PatPair (Annotated s Pat) (Annotated s Pat)
  | PatUnit
  | PatVar Name
  deriving (Eq, Ord)

data Program (s :: Stage) = Program [Annotated s Decl]
  deriving (Eq, Ord)

data Stmt (s :: Stage)
  = StmtBind (Annotated s Bind)
  | StmtExp (Annotated s Exp)
  deriving (Eq, Ord)

data Tok (s :: Stage)
  = TokExp (Annotated s Exp)
  | TokOp Name
  deriving (Eq, Ord)

data Flavor = Plain | Ref | Value | View
  deriving (Eq, Ord)

data TypePat (s :: Stage) = TypePatVar Flavor Name
  deriving (Eq, Ord)

data TypeInstance = Clone | Drop | Copy | Capture | Integral
  deriving (Eq, Ord)

data Type (s :: Stage)
  = TypeApply (Annotated s Type) (Annotated s Type)
  | TypeApplyOp (Annotated s Type) (Annotated s Type)
  | TypeCon Name
  | TypeFn (Annotated s Type) (Annotated s Type)
  | TypeIdentityOp
  | TypePair (Annotated s Type) (Annotated s Type)
  | TypeRef Name
  | TypeSetOp (Set (Annotated s Type))
  | TypeUni Flavor Name
  | TypeUnit
  | TypeVar Flavor Name
  deriving (Eq, Ord)

data QType (s :: Stage)
  = Poly [Annotated s TypePat] [Annotated s TypeConstraint] (Annotated s Type)
  | Mono (Annotated s Type)
  deriving (Eq, Ord)

data Kind (s :: Stage)
  = KindUni Name
  | KindFn (Annotated s Kind) (Annotated s Kind)
  | KindRef
  | KindType
  | KindView
  deriving (Eq, Ord)

data TypeConstraint (s :: Stage)
  = TypeIsEq (Annotated s Type) (Annotated s Type)
  | TypeIsEqIfAffine (Annotated s Type) (Annotated s Type) (Annotated s Type)
  | TypeIsInstance TypeInstance (Annotated s Type)
  | TypeIsIntegralOver (Annotated s Type) Integer
  | TypeIsRef (Annotated s Type)
  | TypeIsRefFree (Annotated s Type) Name
  | TypeIsSub (Annotated s Type) (Annotated s Type)
  | TypeIsSubIfAffine (Annotated s Type) (Annotated s Type) (Annotated s Type)
  | TypeIsValue (Annotated s Type)
  deriving (Eq, Ord)

data KindConstraint (s :: Stage)
  = KindIsEq (Annotated s Kind) (Annotated s Kind)
  | KindIsPlain (Annotated s Kind)
  | KindIsSub (Annotated s Kind) (Annotated s Kind)
  deriving (Eq, Ord)

newtype Requirement a (s :: Stage) = Requirement (Annotated s a)
  deriving (Eq, Ord)

type family Annotation (s :: Stage) a where
  Annotation Kinded Type = Annotated Kinded Kind
  Annotation Kinded TypePat = Annotated Kinded Kind
  Annotation Kinded DeclType = Annotated Kinded Kind
  Annotation Kinded (Requirement KindConstraint) = KindReason
  Annotation Typed DataCon = Annotated Typed QType
  Annotation Typed Exp = Annotated Typed Type
  Annotation Typed Pat = Annotated Typed Type
  Annotation Typed (Requirement TypeConstraint) = TypeReason
  Annotation s a = ()

type Annotated (s :: Stage) a = Tag (Maybe Source, Annotation s a) (a s)

source :: Functor f => (Maybe Source -> f (Maybe Source)) -> Annotated s a -> f (Annotated s a)
source = tag . first

annotation :: Functor f => (Annotation s a -> f (Annotation s a)) -> Annotated s a -> f (Annotated s a)
annotation = tag . second

unsourced :: (Annotation s a ~ ()) => (a s) -> Annotated s a
unsourced x = (Nothing, ()) :< x

written :: Annotated s a -> Colored String
written x = case view source x of
  Just src -> pretty (spanned src ++ if line (end src) > line (start src) then " …" else "")
  Nothing  -> error "written: term has no source"

data TypeReason
  = TypeReasonApply (Annotated Typed Exp)
  | TypeReasonBind (Annotated Typed Bind)
  | TypeReasonCaptured Name
  | TypeReasonCaseCongruence
  | TypeReasonConstructor Name
  | TypeReasonFunctionCongruence Name (Maybe (Annotated Typed QType))
  | TypeReasonHole
  | TypeReasonIfCondition
  | TypeReasonIfCongruence
  | TypeReasonIntegerLiteral Integer
  | TypeReasonMultiAlias Name
  | TypeReasonMultiUse Name
  | TypeReasonNotConsumed Name
  | TypeReasonNotConsumedInBranch Name
  | TypeReasonRead Name
  | TypeReasonSignature (Annotated Typed Type)
  | TypeReasonSpecialization Name
  | TypeReasonSwitchCondition
  | TypeReasonSwitchCongruence
  deriving (Eq, Ord)

data KindReason
  = KindReasonData Name [Annotated Kinded TypePat]
  | KindReasonDataCon (Annotated Kinded DataCon)
  | KindReasonQType (Annotated Kinded QType)
  | KindReasonTypeApply (Annotated Kinded Type)
  | KindReasonTypeApplyOp (Annotated Kinded Type)
  | KindReasonType (Annotated Kinded Type)
  | KindReasonTypePat (Annotated Kinded TypePat)
  deriving (Eq, Ord)

-- TODO what about TypeApply?
isTypeOp :: Annotated s Type -> Bool
isTypeOp t = case view value t of
  TypeIdentityOp -> True
  TypeRef _      -> True
  TypeSetOp _    -> True
  TypeUni Ref _  -> True
  TypeUni View _ -> True
  TypeVar Ref _  -> True
  TypeVar View _ -> True
  _              -> False
