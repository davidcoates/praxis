{-# LANGUAGE QuasiQuotes #-}

module RecSpec where

import           Test.Hspec
import           Text.RawString.QQ

import           Introspect
import           Util


spec :: Spec
spec = do

  describe "recursion (fac)" $ do

    let program = [r|
rec
  fac = cases
    0 -> 1 : I64
    n -> n * fac (n - 1)
|]

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
rec
  fac = \ arg -> case arg of
    0 -> 1 : I64
    n -> multiply ( n , fac ( subtract ( n , 1 ) ) )
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
rec
  fac = \ [I64] arg -> [I64] case [I64] arg of
    [I64] 0 -> [I64] 1 : I64
    [I64] n -> [( I64 , I64 ) -> I64] multiply ( [I64] n , [I64 -> I64] fac ( [( I64 , I64 ) -> I64] subtract ( [I64] n , [I64] 1 ) ) )
|]

    it "evals" $ do
      runEvaluate program "fac 0"  `shouldReturn` "1"
      runEvaluate program "fac 5"  `shouldReturn` "120"
      runEvaluate program "fac 15" `shouldReturn` "1307674368000"


  describe "mutual recursion (is_even / is_odd)" $ do

    let program = [r|
rec
  is_even = cases
    0 -> True
    n -> is_odd (n - 1)

  is_odd = cases
    0 -> False
    n -> is_even (n - 1)
|]

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
rec
  is_even = \ arg -> case arg of
    0 -> True
    n -> is_odd ( subtract ( n , 1 ) )
  is_odd = \ arg -> case arg of
    0 -> False
    n -> is_even ( subtract ( n , 1 ) )
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
rec
  is_even = \ [I32] arg -> [Bool] case [I32] arg of
    [I32] 0 -> [Bool] True
    [I32] n -> [I32 -> Bool] is_odd ( [( I32 , I32 ) -> I32] subtract ( [I32] n , [I32] 1 ) )
  is_odd = \ [I32] arg -> [Bool] case [I32] arg of
    [I32] 0 -> [Bool] False
    [I32] n -> [I32 -> Bool] is_even ( [( I32 , I32 ) -> I32] subtract ( [I32] n , [I32] 1 ) )
|]

    it "evals" $ do
      runEvaluate program "is_even 0" `shouldReturn` "True"
      runEvaluate program "is_even 1" `shouldReturn` "False"
      runEvaluate program "is_even 2" `shouldReturn` "True"
      runEvaluate program "is_even 3" `shouldReturn` "False"
      runEvaluate program "is_odd 0" `shouldReturn` "False"
      runEvaluate program "is_odd 1" `shouldReturn` "True"
      runEvaluate program "is_odd 2" `shouldReturn` "False"
      runEvaluate program "is_odd 3" `shouldReturn` "True"

    describe "with a polymorphic member" $ do

      let program = [r|
rec
  is_even : forall a | a : Drop. (a, I32) -> Bool
  is_even = cases
    (_, 0) -> True
    (_, n) -> is_odd (n - 1)

  is_odd : I32 -> Bool
  is_odd = cases
    0 -> False
    n -> is_even ((), n - 1)
|]

      it "evals" $ do
        runEvaluate program "is_even ('c', 4)" `shouldReturn` "True"
        runEvaluate program "is_odd 2" `shouldReturn` "False"


  describe "datatype declared after its use" $ do

    let program = [r|
rec
  sum : List I32 -> I32
  sum = cases
    Nil          -> 0
    Cons (x, xs) -> x + sum xs

  datatype List a = Nil | Cons (a, List a)
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
rec
  sum : List I32 -> I32 = \ [List I32] arg -> [I32] case [List I32] arg of
    [List I32] Nil -> [I32] 0
    [List I32] Cons ( [I32] x , [List I32] xs ) -> [( I32 , I32 ) -> I32] add ( [I32] x , [List I32 -> I32] sum [List I32] xs )
  datatype boxed List a = [forall a . List a] Nil | [forall a . ( a , List a ) -> List a] Cons ( a , List a )
|]

    describe "constraint implied through the datatype" $ do

      let program = [r|
rec
  f : forall a | List a : Drop. (Bool, List a, a) -> ((), ())
  f (b, xs, x) = if b then f (False, xs, x) else (drop xs, drop x)

  datatype List a = Nil | Cons (a, List a)
|]

      it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
rec
  f : forall a | List a : Drop . ( Bool , List a , a ) -> ( ( ) , ( ) ) = \ ( [Bool] b , [List a] xs , [a] x ) -> [( ( ) , ( ) )] if [Bool] b then [( Bool , List a , a ) -> ( ( ) , ( ) )] f ( [Bool] False , [List a] xs , [a] x ) else ( [List a -> ( )] drop [List a] xs , [a -> ( )] drop [a] x )
  datatype boxed List a = [forall a . List a] Nil | [forall a . ( a , List a ) -> List a] Cons ( a , List a )
|]

    describe "redundant constraint on the datatype" $ do

      let program = [r|
rec
  f : forall a | List I32 : Drop. (Bool, a) -> a
  f (b, x) = if b then f (False, x) else x

  datatype List a = Nil | Cons (a, List a)
|]

      it "does not type check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
type check error at <program>:3:18: redundant constraint: List I32 : Drop
|]
