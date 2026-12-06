module Eval.Value
  ( Value(..)
  , integerToValue
  , valueToInteger
  , lenArray
  , readArray
  , writeArray
  , newArray
  ) where

import {-# SOURCE #-}           Praxis           (Praxis, liftIOUnsafe, throw)

import                          Common
import                          Data.Array.IO    (IOArray)
import                qualified Data.Array.IO    as ArrayIO
import                          System.IO.Unsafe (unsafePerformIO)
import                qualified Term


-- Indexed by Int, so that an empty array has bounds (0, -1) rather than wrapping around
type Array = IOArray Int Value

data Value
  = Array Array
  | Bool Bool
  | Char Char
  | Data Name (Maybe Value)
  | Fn (Value -> Praxis Value)
  | I8 I8
  | I16 I16
  | I32 I32
  | I64 I64
  | ISize ISize
  | Pair Value Value
  | String String
  | U8 U8
  | U16 U16
  | U32 U32
  | U64 U64
  | USize USize
  | Unit

integerToValue :: Name -> Integer -> Value
integerToValue n = case nameString n of
  "I8"    -> I8    . fromInteger
  "I16"   -> I16   . fromInteger
  "I32"   -> I32   . fromInteger
  "I64"   -> I64   . fromInteger
  "ISize" -> ISize . fromInteger
  "U8"    -> U8    . fromInteger
  "U16"   -> U16   . fromInteger
  "U32"   -> U32   . fromInteger
  "U64"   -> U64   . fromInteger
  "USize" -> USize . fromInteger
  s       -> error ("integerToValue: " ++ s ++ " is not an integer type")

valueToInteger :: Value -> Integer
valueToInteger v = case v of
  I8    v -> toInteger v
  I16   v -> toInteger v
  I32   v -> toInteger v
  I64   v -> toInteger v
  ISize v -> toInteger v
  U8    v -> toInteger v
  U16   v -> toInteger v
  U32   v -> toInteger v
  U64   v -> toInteger v
  USize v -> toInteger v
  _       -> error "valueToInteger: not an integer"

lenArray :: Array -> Praxis USize
lenArray a = liftIOUnsafe (fromIntegral . ArrayIO.rangeSize <$> ArrayIO.getBounds a)

readArray :: Array -> USize -> Praxis Value
readArray a i = do
  checkBounds a i
  liftIOUnsafe (ArrayIO.readArray a (fromIntegral i))

writeArray :: Array -> USize -> Value -> Praxis ()
writeArray a i e = do
  checkBounds a i
  liftIOUnsafe (ArrayIO.writeArray a (fromIntegral i) e)

checkBounds :: Array -> USize -> Praxis ()
checkBounds a i = do
  n <- lenArray a
  when (i >= n) $ throw ("array index out of bounds" :: String)

newArray :: [Value] -> Praxis Value
newArray vs = liftIOUnsafe (Array <$> ArrayIO.newListArray (0, length vs - 1) vs)

instance Show Value where
  show value = case value of
    Array a       -> let vs = unsafePerformIO (ArrayIO.getElems a) in "[" ++ intercalate ", " (map show vs) ++ "]" -- eek!
    Bool b        -> show b
    Char c        -> show (Term.Char c)
    Data n v      -> show n ++ maybe "" ((" " ++) . showPayload) v
    Fn f          -> "«function»"
    Pair a b      -> "(" ++ show a ++ ", " ++ show b ++ ")"
    String s      -> show (Term.String s)
    I8 i          -> show i
    I16 i         -> show i
    I32 i         -> show i
    I64 i         -> show i
    ISize i       -> show i
    U8 i          -> show i
    U16 i         -> show i
    U32 i         -> show i
    U64 i         -> show i
    USize i       -> show i
    Unit          -> "()"
    where
      showPayload v = if parenthesized v then "(" ++ show v ++ ")" else show v
      parenthesized = \case
        Data _ (Just _) -> True
        I8 i            -> i < 0
        I16 i           -> i < 0
        I32 i           -> i < 0
        I64 i           -> i < 0
        ISize i         -> i < 0
        _               -> False
