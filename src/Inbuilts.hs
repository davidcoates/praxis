{-# LANGUAGE QuasiQuotes #-}

module Inbuilts
  ( importInbuilts
  , prelude
  , integral
  , clone
  , drop
  , copy
  , capture
  ) where

import           Check.State

import           Common
import           Praxis
import           Prelude           hiding (drop)
import           Term              hiding (Lit (..), Pair, Unit)

import qualified Data.Map.Strict   as Map
import           Text.RawString.QQ


initialTypeConEnv :: TypeConEnv
initialTypeConEnv = Map.fromList
  [ (mkName "Array",    fn ty ty)         -- Type -> Type
  , (mkName "Bool",     ty)               -- Type
  , (mkName "Char",     ty)               -- Type
  , (mkName "Fn",       fn ty (fn ty ty)) -- Type -> Type -> Type
  , (mkName "I8",       ty)               -- Type
  , (mkName "I16",      ty)               -- Type
  , (mkName "I32",      ty)               -- Type
  , (mkName "I64",      ty)               -- Type
  , (mkName "ISize",    ty)               -- Type
  , (mkName "Ref",      fn ty ty)         -- Type -> Type
  , (mkName "String",   ty)               -- Type
  , (mkName "U8",       ty)               -- Type
  , (mkName "U16",      ty)               -- Type
  , (mkName "U32",      ty)               -- Type
  , (mkName "U64",      ty)               -- Type
  , (mkName "USize",    ty)               -- Type
  , (mkName "Unit",     ty)               -- Type
  , (mkName "Pair",     fn ty (fn ty ty)) -- Type -> Type -> Type
  ] where
    ty = unsourced KindType
    fn k1 k2 = unsourced (KindFn k1 k2)

-- | The storage of the inbuilt type constructors that take arguments.
initialStorageEnv :: StorageEnv
initialStorageEnv = Map.fromList
  [ (mkName "Array", [Indirect])
  , (mkName "Fn",    [Indirect, Indirect])
  , (mkName "Pair",  [Inline, Inline])
  , (mkName "Ref",   [Inline])
  ]


integral :: Typed Type -> Typed TypeConstraint
integral t = unsourced (TypeIsInstance Integral t)

clone :: Typed Type -> Typed TypeConstraint
clone t = unsourced (TypeIsInstance Clone t)

drop :: Typed Type -> Typed TypeConstraint
drop t = unsourced (TypeIsInstance Drop t)

copy :: Typed Type -> Typed TypeConstraint
copy t = unsourced (TypeIsInstance Copy t)

capture :: Typed Type -> Typed TypeConstraint
capture t = unsourced (TypeIsInstance Capture t)

initialInstanceEnv :: InstanceEnv
initialInstanceEnv = Map.fromList
  [ (mkName "Array", Map.fromList
    [ (Clone, \[t] -> IsInstanceOnlyIf [clone t])
    , (Drop,  \[t] -> IsInstanceOnlyIf [drop t])
    ]
    )
  , (mkName "Bool", primitive)
  , (mkName "Char", primitive)
  , (mkName "Fn", Map.fromList
    [ (Clone,   \_ -> IsInstance)
    , (Drop,    \_ -> IsInstance)
    , (Copy,    \_ -> IsInstance)
    , (Capture, \_ -> IsInstance)
    ]
    )
  , (mkName "I8",    integralInst)
  , (mkName "I16",   integralInst)
  , (mkName "I32",   integralInst)
  , (mkName "I64",   integralInst)
  , (mkName "ISize", integralInst)
  , (mkName "Pair", Map.fromList
    [ (Clone,   \[a, b] -> IsInstanceOnlyIf [clone a, clone b])
    , (Drop,    \[a, b] -> IsInstanceOnlyIf [drop a, drop b])
    , (Copy,    \[a, b] -> IsInstanceOnlyIf [copy a, copy b])
    , (Capture, \[a, b] -> IsInstanceOnlyIf [capture a, capture b])
    ]
    )
  , (mkName "Ref", Map.fromList
    [ (Clone, \_ -> IsInstance)
    , (Drop,  \_ -> IsInstance)
    , (Copy,  \_ -> IsInstance)
    ]
    )
  , (mkName "String", Map.fromList
    [ (Clone, \_ -> IsInstance)
    , (Drop,  \_ -> IsInstance)
    ]
    )
  , (mkName "U8",    integralInst)
  , (mkName "U16",   integralInst)
  , (mkName "U32",   integralInst)
  , (mkName "U64",   integralInst)
  , (mkName "USize", integralInst)
  , (mkName "Unit", primitive)
  ] where
    primitive = Map.fromList
      [ (Clone,   \_ -> IsInstance)
      , (Drop,    \_ -> IsInstance)
      , (Copy,    \_ -> IsInstance)
      , (Capture, \_ -> IsInstance)
      ]
    integralInst = primitive `Map.union` Map.fromList
      [ (Integral, \_ -> IsInstance)
      ]


inbuilts :: [(Inbuilt, Typed QType)]
inbuilts =
  [ (InbuiltAdd,      poly [pa] [integral a] (fn (pair a a) a))                     -- forall a | a : Integral. (a, a) -> a  (TODO should be Num, not Integral)
  , (InbuiltSubtract, poly [pa] [integral a] (fn (pair a a) a))                     -- forall a | a : Integral. (a, a) -> a
  , (InbuiltMultiply, poly [pa] [integral a] (fn (pair a a) a))                     -- forall a | a : Integral. (a, a) -> a
  , (InbuiltNegate,   poly [pa] [integral a] (fn a a))                              -- forall a | a : Integral. a -> a
  , (InbuiltGetInt,   poly [pa] [integral a] (fn unit a))                           -- forall a | a : Integral. () -> a
  , (InbuiltGetStr,   mono (fn unit string))                                        -- () -> String
  , (InbuiltGetLine,  mono (fn unit (option string)))                               -- () -> Option String
  , (InbuiltPutInt,   poly [pa] [integral a] (fn a unit))                           -- forall a | a : Integral. a -> ()
  , (InbuiltPutStr,   poly [pr] [] (fn (op r string) unit))                         -- forall &r. &r String -> ()
  , (InbuiltPutStrLn, poly [pr] [] (fn (op r string) unit))                         -- forall &r. &r String -> ()
  , (InbuiltCompose,  poly [pa, pb, pc] [] (fn (pair (fn b c) (fn a b)) (fn a c)))  -- forall a b c. (b -> c, a -> b) -> a -> c
  , (InbuiltPrint,    poly [pr, pa] [] (fn (op r a) unit))                          -- forall &r a. &r a -> ()  (TODO should have Show constraint)
  , (InbuiltNewArray, poly [pa] [] (fn (pair usize (fn unit a)) (array a)))         -- forall a. (USize, () -> a) -> Array a
  , (InbuiltAtArray,  poly [pr, pa] [] (fn (pair (op r (array a)) usize) (op r a))) -- forall &r a. (&r Array a, USize) -> &r a
  , (InbuiltLenArray, poly [pr, pa] [] (fn (op r (array a)) usize))                 -- forall &r a. &r Array a -> USize
  , (InbuiltSetArray, poly [pa] [] (fn (pair (array a) (pair usize a)) (array a)))  -- forall a. (Array a, USize, a) -> Array a
  , (InbuiltNot,      mono (fn bool bool))                                          -- Bool -> Bool
  , (InbuiltOr,       mono (fn (pair bool bool) bool))                              -- (Bool, Bool) -> Bool
  , (InbuiltAnd,      mono (fn (pair bool bool) bool))                              -- (Bool, Bool) -> Bool
  , (InbuiltEq,       poly [pa] [integral a] (fn (pair a a) bool))                  -- forall a | a : Integral. (a, a) -> Bool  (TODO should be Eq, not Integral)
  , (InbuiltNeq,      poly [pa] [integral a] (fn (pair a a) bool))                  -- forall a | a : Integral. (a, a) -> Bool
  , (InbuiltLt,       poly [pa] [integral a] (fn (pair a a) bool))                  -- forall a | a : Integral. (a, a) -> Bool  (TODO should be Ord, not Integral)
  , (InbuiltGt,       poly [pa] [integral a] (fn (pair a a) bool))                  -- forall a | a : Integral. (a, a) -> Bool
  , (InbuiltLte,      poly [pa] [integral a] (fn (pair a a) bool))                  -- forall a | a : Integral. (a, a) -> Bool
  , (InbuiltGte,      poly [pa] [integral a] (fn (pair a a) bool))                  -- forall a | a : Integral. (a, a) -> Bool
  , (InbuiltCopy,     poly [pa] [copy a] (fn a a))                                  -- forall a | a : Copy. a -> a
  , (InbuiltDrop,     poly [pa] [drop a] (fn a unit))                               -- forall a | a : Drop. a -> ()
  ] where
    poly vs cs ty = unsourced (Poly vs cs ty)
    mono ty = unsourced (Mono ty)
    var flavor name = (unsourced (TypePatVar flavor (mkName name)), unsourced (TypeVar flavor (mkName name)))
    (pa, a) = var Plain "a"
    (pb, b) = var Plain "b"
    (pc, c) = var Plain "c"
    (pr, r) = var Ref "r"
    con name = unsourced (TypeCon (mkName name))
    array ty = unsourced (TypeApply (con "Array") ty)
    option ty = unsourced (TypeApply (con "Option") ty)
    bool = con "Bool"
    string = con "String"
    usize = con "USize"
    unit = unsourced TypeUnit
    fn ty1 ty2 = unsourced (TypeFn ty1 ty2)
    pair ty1 ty2 = unsourced (TypePair ty1 ty2)
    op o ty = unsourced (TypeApplyOp o ty)


initialInbuiltEnv :: InbuiltEnv
initialInbuiltEnv = Map.fromList [ (mkName (show inbuilt), (inbuilt, qTy)) | (inbuilt, qTy) <- inbuilts ]

importInbuilts :: Praxis ()
importInbuilts = do
  checkState . instanceEnv .= initialInstanceEnv
  checkState . kindState . typeConEnv .= initialTypeConEnv
  checkState . kindState . storageEnv .= initialStorageEnv
  checkState . typeState . inbuiltEnv .= initialInbuiltEnv


-- TODO interfaces
prelude = [r|

-- Data types
datatype Option a = Some a | None

-- Functions
const : forall a b | a : Capture, b : Drop. a -> b -> a
const x _ = x

-- Operators
operator (_ + _) = add where
  left associative

operator (_ - _) = subtract where
  left associative
  precedence equal (_ + _)

operator (_ * _) = multiply where
  left associative
  precedence above (_ + _)

operator (- _) = negate where
  precedence above (_ * _)

operator (! _) = not

operator (_ && _) = and where
  left associative
  precedence below (! _)

operator (_ || _) = or where
  left associative
  precedence below (_ && _)

operator (_ == _) = eq where
  precedence
    below (_ + _)
    below (! _)
    above (_ && _)

operator (_ != _) = neq where
  precedence equal (_ == _)

operator (_ < _) = lt where
  precedence equal (_ == _)

operator (_ > _) = gt where
  precedence equal (_ == _)

operator (_ <= _) = lte where
  precedence equal (_ == _)

operator (_ >= _) = gte where
  precedence equal (_ == _)

operator (_ [ _ ]) = at_array where
  precedence
    above (- _)
    above (! _)

operator (_ . _) = compose where
  right associative
  precedence below (_ [ _ ])

operator (_ [ _ ] <- _) = set_array where
  precedence
    below (_ || _)
    below (_ . _)

|]
