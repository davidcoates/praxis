{-# LANGUAGE QuasiQuotes #-}

module EnumSpec where

import           Test.Hspec
import           Text.RawString.QQ

import           Introspect
import           Util


spec :: Spec
spec = describe "enum Color" $ do

  let program = [r|
enum Color = Red | Green | Blue

color_to_char color = case color of
  Red   -> 'R'
  Green -> 'G'
  Blue  -> 'B'
|]

  it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
enum Color = Red | Green | Blue
color_to_char = \ color -> case color of
  Red -> 'R'
  Green -> 'G'
  Blue -> 'B'
|]

  it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
enum Color = Red | Green | Blue
color_to_char = \ [Color] color -> [Char] case [Color] color of
  [Color] Red -> [Char] 'R'
  [Color] Green -> [Char] 'G'
  [Color] Blue -> [Char] 'B'
|]

  it "evals" $ do
    runEvaluate program "color_to_char Blue" `shouldReturn` "'B'"

  describe "pattern with argument" $ do

    let program = [r|
enum Color = Red | Green | Blue

is_red : Color -> Bool
is_red (Red ()) = True
is_red _ = False
|]

    it "does not type check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
type check error at <program>:5:8: unexpected argument in enum pattern Red
|]
