{-# LANGUAGE QuasiQuotes #-}

module SubtypeSpec where

import           Test.Hspec
import           Text.RawString.QQ

import           Introspect
import           Util


spec :: Spec
spec = do

  describe "signature widening a value to a view" $ do

    let program = trim [r|
forge : forall ?v. Array I32 -> ?v Array I32
forge x = (x : ?v Array I32)
|]

    it "does not type check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
type check error: unable to satisfy: @ ~ ?v
  | derived from: Array I32 <: ?v Array I32
  | primary cause: signature ?v Array I32 at <program>:2:11
  | secondary cause: function forge with signature forall ?v. Array I32 -> ?v Array I32 at <program>:1:1
|]

  describe "signature widening a reference to a view set" $ do

    let program = trim [r|
pick : forall &r &s. (Bool, &r Array I32, &s Array I32) -> {&r, &s} Array I32
pick (c, x, y) = if c then (x : {&r, &s} Array I32) else (y : {&r, &s} Array I32)
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
pick : forall &r &s . ( Bool , &r Array I32 , &s Array I32 ) -> { &r , &s } Array I32 = \ ( [Bool] c , [&r Array I32] x , [&s Array I32] y ) -> [{ &r , &s } Array I32] if [Bool] c then [&r Array I32] x : { &r , &s } Array I32 else [&s Array I32] y : { &r , &s } Array I32
|]
