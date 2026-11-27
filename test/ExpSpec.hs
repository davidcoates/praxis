{-# LANGUAGE QuasiQuotes #-}

module ExpSpec where

import           Test.Hspec
import           Text.RawString.QQ

import           Introspect
import           Util


spec :: Spec
spec = do

  describe "do" $ do

    let program = [r|
foo = do
  let x = 1
  ()
  let y = 2
  x + y
|]

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
foo = let x = 1 in ( ) seq let y = 2 in add ( x , y )
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
foo = [I32] let [I32] x = [I32] 1 in [I32] [( )] ( ) seq [I32] let [I32] y = [I32] 2 in [( I32 , I32 ) -> I32] add ( [I32] x , [I32] y )
|]

    it "evals" $ runEvaluate program "foo" `shouldReturn` "3"


  describe "tuple" $ do

    let program = "x = (1, True, \"abc\")"
    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
x = ( 1 , True , "abc" )
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
x = ( [I32] 1 , [Bool] True , [String] "abc" )
|]


  describe "if then else (min)" $ do

    let program = "min (x, y) = if x < y then x else y"

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
min = \ ( x , y ) -> if lt ( x , y ) then x else y
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
min = \ ( [I32] x , [I32] y ) -> [I32] if [( I32 , I32 ) -> Bool] lt ( [I32] x , [I32] y ) then [I32] x else [I32] y
|]

    it "evals" $ do
      runEvaluate program "min (1, 2)" `shouldReturn` "1"
      runEvaluate program "min (2, 1)" `shouldReturn` "1"
      runEvaluate program "min (1, 1)" `shouldReturn` "1"


  describe "switch (sign)" $ do

    let program = [r|
sign : I32 -> I32
sign n = switch
  n  < 0 -> -1
  n == 0 ->  0
  n  > 0 ->  1
|]

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
sign : I32 -> I32 = \ n -> switch
  lt ( n , 0 ) -> -1
  eq ( n , 0 ) -> 0
  gt ( n , 0 ) -> 1
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
sign : I32 -> I32 = \ [I32] n -> [I32] switch
  [( I32 , I32 ) -> Bool] lt ( [I32] n , [I32] 0 ) -> [I32] -1
  [( I32 , I32 ) -> Bool] eq ( [I32] n , [I32] 0 ) -> [I32] 0
  [( I32 , I32 ) -> Bool] gt ( [I32] n , [I32] 0 ) -> [I32] 1
|]

    it "evals" $ do
      runEvaluate program "sign 0"    `shouldReturn` "0"
      runEvaluate program "sign 10"   `shouldReturn` "1"
      runEvaluate program "sign (-5)" `shouldReturn` "-1"
      runEvaluate program "sign -5"   `shouldReturn` "-1"
      runEvaluate program "sign - 5"  `shouldReturn` trim [r|
type check error: unable to satisfy: I32 -> I32 : Integral
  | primary cause: specialization of subtract at <expression>:1:6
  | secondary cause: application sign - 5 at <expression>:1:1
|]  -- Note: Parses as "sign - 5" (binary subtract)
