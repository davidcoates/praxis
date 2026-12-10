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
type check error: unable to satisfy: @ <: ?v
  | derived from: Array I32 <: ?v Array I32
  | primary cause: signature ?v Array I32 at <program>:2:11
  | secondary cause: function forge with signature forall ?v. Array I32 -> ?v Array I32 at <program>:1:1
|]
