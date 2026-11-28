{-# LANGUAGE QuasiQuotes #-}

module Inbuilts
  ( runWithPrelude
  , integral
  , clone
  , drop
  , copy
  , capture
  ) where

import           Check.State

import           Common
import           Introspect
import qualified Parse             (run)
import           Praxis
import           Prelude           hiding (drop)
import           Stage
import           Term              hiding (Lit (..), Pair, Unit)

import qualified Data.Map.Strict   as Map
import           System.IO.Unsafe  (unsafePerformIO)
import           Text.RawString.QQ


runInternal :: Praxis a -> a
runInternal c = case unsafePerformIO (runPraxis (flags . silent .= True >> c)) of
  Left e  -> error ("internal computation failed: " ++ e)
  Right x -> x

kind :: String -> Annotated Kinded Kind
kind s = cast $ runInternal (Parse.run "<inbuilt>" s) where
  cast :: forall a. IsTerm a => Annotated Bare a -> Annotated Kinded a
  cast ((src, _) :< term) = case termT :: TermT a of
    KindT -> (src, ()) :< runIdentity (recurseTerm (Identity . cast) term)
    _     -> error "cast: unexpected term"

initialTypeConEnv :: TypeConEnv
initialTypeConEnv = Map.fromList
  [ (mkName "Array",    kind "Type -> Type")
  , (mkName "Bool",     kind "Type")
  , (mkName "Char",     kind "Type")
  , (mkName "Fn",       kind "Type -> Type -> Type")
  , (mkName "I8",       kind "Type")
  , (mkName "I16",      kind "Type")
  , (mkName "I32",      kind "Type")
  , (mkName "I64",      kind "Type")
  , (mkName "ISize",    kind "Type")
  , (mkName "Ref",      kind "Type -> Type")
  , (mkName "String",   kind "Type")
  , (mkName "U8",       kind "Type")
  , (mkName "U16",      kind "Type")
  , (mkName "U32",      kind "Type")
  , (mkName "U64",      kind "Type")
  , (mkName "USize",    kind "Type")
  , (mkName "Unit",     kind "Type")
  , (mkName "Pair",     kind "Type -> Type -> Type")
  ]

-- | The storage of the inbuilt type constructors that take arguments.
initialStorageEnv :: StorageEnv
initialStorageEnv = Map.fromList
  [ (mkName "Array", [Indirect])
  , (mkName "Fn",    [Indirect, Indirect])
  , (mkName "Pair",  [Inline, Inline])
  , (mkName "Ref",   [Inline])
  ]


integral :: Annotated Typed Type -> Annotated Typed TypeConstraint
integral t = unsourced (TypeIsInstance Integral t)

clone :: Annotated Typed Type -> Annotated Typed TypeConstraint
clone t = unsourced (TypeIsInstance Clone t)

drop :: Annotated Typed Type -> Annotated Typed TypeConstraint
drop t = unsourced (TypeIsInstance Drop t)

copy :: Annotated Typed Type -> Annotated Typed TypeConstraint
copy t = unsourced (TypeIsInstance Copy t)

capture :: Annotated Typed Type -> Annotated Typed TypeConstraint
capture t = unsourced (TypeIsInstance Capture t)

initialInstanceEnv :: InstanceEnv
initialInstanceEnv = Map.fromList
  [ (mkName "Array", Map.fromList
    [ (Clone, \[t] -> (Native, IsInstanceOnlyIf [clone t]))
    , (Drop,  \[t] -> (Native, IsInstanceOnlyIf [drop t]))
    ]
    )
  , (mkName "Bool", primitive)
  , (mkName "Char", primitive)
  , (mkName "Fn", Map.fromList
    [ (Clone,   \_ -> (Native, IsInstance))
    , (Drop,    \_ -> (Native, IsInstance))
    , (Copy,    \_ -> (Native, IsInstance))
    , (Capture, \_ -> (Native, IsInstance))
    ]
    )
  , (mkName "I8",    integralInst)
  , (mkName "I16",   integralInst)
  , (mkName "I32",   integralInst)
  , (mkName "I64",   integralInst)
  , (mkName "ISize", integralInst)
  , (mkName "Pair", Map.fromList
    [ (Clone,   \[a, b] -> (Trivial, IsInstanceOnlyIf [clone a, clone b]))
    , (Drop,    \[a, b] -> (Trivial, IsInstanceOnlyIf [drop a, drop b]))
    , (Copy,    \[a, b] -> (Trivial, IsInstanceOnlyIf [copy a, copy b]))
    , (Capture, \[a, b] -> (Trivial, IsInstanceOnlyIf [capture a, capture b]))
    ]
    )
  , (mkName "Ref", Map.fromList
    [ (Clone, \_ -> (Trivial, IsInstance))
    , (Drop,  \_ -> (Trivial, IsInstance))
    , (Copy,  \_ -> (Trivial, IsInstance))
    ]
    )
  , (mkName "String", Map.fromList
    [ (Clone, \_ -> (Native, IsInstance))
    , (Drop,  \_ -> (Native, IsInstance))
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
      [ (Clone,   \_ -> (Trivial, IsInstance))
      , (Drop,    \_ -> (Trivial, IsInstance))
      , (Copy,    \_ -> (Trivial, IsInstance))
      , (Capture, \_ -> (Trivial, IsInstance))
      ]
    integralInst = primitive `Map.union` Map.fromList
      [ (Integral, \_ -> (Native, IsInstance))
      ]


inbuilts :: [(Inbuilt, Annotated Typed QType)]
inbuilts =
  [ (InbuiltAdd,      poly "forall a | a : Integral. (a, a) -> a") -- TODO should be Num, not Integral
  , (InbuiltSubtract, poly "forall a | a : Integral. (a, a) -> a")
  , (InbuiltMultiply, poly "forall a | a : Integral. (a, a) -> a")
  , (InbuiltNegate,   poly "forall a | a : Integral. a -> a")
  , (InbuiltGetInt,   poly "forall a | a : Integral. () -> a")
  , (InbuiltGetStr,   poly "() -> String")
  , (InbuiltPutInt,   poly "forall a | a : Integral. a -> ()")
  , (InbuiltPutStr,   poly "forall &r. &r String -> ()")
  , (InbuiltPutStrLn, poly "forall &r. &r String -> ()")
  , (InbuiltCompose,  poly "forall a b c. (b -> c, a -> b) -> a -> c")
  , (InbuiltPrint,    poly "forall &r a. &r a -> ()") -- TODO should have Show constraint
  , (InbuiltNewArray, poly "forall a. (USize, () -> a) -> Array a")
  , (InbuiltAtArray,  poly "forall &r a. (&r Array a, USize) -> &r a")
  , (InbuiltLenArray, poly "forall &r a. &r Array a -> USize")
  , (InbuiltSetArray, poly "forall a. (Array a, USize, a) -> Array a")
  , (InbuiltNot,      poly "Bool -> Bool")
  , (InbuiltOr,       poly "(Bool, Bool) -> Bool")
  , (InbuiltAnd,      poly "(Bool, Bool) -> Bool")
  , (InbuiltEq,       poly "forall a | a : Integral. (a, a) -> Bool") -- TODO should be Eq, not Integral
  , (InbuiltNeq,      poly "forall a | a : Integral. (a, a) -> Bool")
  , (InbuiltLt,       poly "forall a | a : Integral. (a, a) -> Bool") -- TODO should be Ord, not Integral
  , (InbuiltGt,       poly "forall a | a : Integral. (a, a) -> Bool")
  , (InbuiltLte,      poly "forall a | a : Integral. (a, a) -> Bool")
  , (InbuiltGte,      poly "forall a | a : Integral. (a, a) -> Bool")
  , (InbuiltCopy,     poly "forall a | a : Copy. a -> a")
  , (InbuiltDrop,     poly "forall a | a : Drop. a -> ()")
  ]


initialInbuiltEnv :: InbuiltEnv
initialInbuiltEnv = Map.fromList [ (mkName (show inbuilt), (inbuilt, qTy)) | (inbuilt, qTy) <- inbuilts ]

mono :: String -> Annotated Typed Type
mono s = cast $ runInternal (checkState . kindState . typeConEnv .= initialTypeConEnv >> Parse.run "<inbuilt>" s) where
  cast :: forall a. IsTerm a => Annotated Bare a -> Annotated Typed a
  cast ((src, _) :< term) = case termT :: TermT a of
    TypeT -> (src, ()) :< runIdentity (recurseTerm (Identity . cast) term)
    _     -> error "cast: unexpected term"

poly :: String -> Annotated Typed QType
poly s = cast $ runInternal (checkState . kindState . typeConEnv .= initialTypeConEnv >> Parse.run "<inbuilt>" s) where
  cast :: forall a. IsTerm a => Annotated Bare a -> Annotated Typed a
  cast ((src, _) :< term) = case termT :: TermT a of
    TypeT           -> (src, ()) :< runIdentity (recurseTerm (Identity . cast) term)
    QTypeT          -> (src, ()) :< runIdentity (recurseTerm (Identity . cast) term)
    TypePatT        -> (src, ()) :< runIdentity (recurseTerm (Identity . cast) term)
    TypeConstraintT -> (src, ()) :< runIdentity (recurseTerm (Identity . cast) term)
    _               -> error "cast: unexpected term"

runWithPrelude :: Praxis a -> IO (Either String a)
runWithPrelude c = runPraxis (importPrelude >> c) where
  importPrelude :: Praxis ()
  importPrelude = do
    checkState . instanceEnv .= initialInstanceEnv
    checkState . kindState . typeConEnv .= initialTypeConEnv
    checkState . kindState . storageEnv .= initialStorageEnv
    checkState . typeState . inbuiltEnv .= initialInbuiltEnv
    flags . silent .= True
    Parse.run "<prelude>" prelude :: Praxis (Annotated Bare Program)
    flags . silent .= False


-- TODO interfaces
prelude = [r|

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

operator (_ . _) = compose where
  right associative

operator (_ [ _ ]) = at_array

operator (_ [ _ ] <- _) = set_array

operator (! _) = not

operator (_ && _) = and where
  left associative
  precedence below (! _)

operator (_ || _) = or where
  left associative
  precedence below (_ && _)

operator (_ == _) = eq where
  precedence below (_ + _)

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

|]
