{-# LANGUAGE QuasiQuotes #-}

module KindSpec where

import           Test.Hspec
import           Text.RawString.QQ

import           Introspect
import           Util


spec :: Spec
spec = do

  describe "subkinds" $ do

    describe "View & is a subkind of View ?" $ do

      let program = trim [r|
datatype Foo ?v a = Foo ?v a

datatype Bar &v a = Bar (Foo &v a)
  |]

      it "kind checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
datatype unboxed Foo ?v a = [forall ?v a . ?v a -> Foo ?v a] Foo ?v a
datatype unboxed Bar &v a = [forall &v a . Foo &v a -> Bar &v a] Bar Foo &v a
|]


    describe "View ? is not a subkind of View &" $ do

      let program = trim [r|
datatype Foo &v a = Foo &v a

datatype Bar ?v a = Bar (Foo ?v a)
  |]

      it "does not kind check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
kind check error: unable to satisfy: View <: Ref
  | primary cause: type application Foo ?v at <program>:3:26
  | secondary causes:
  | - data type Foo with argument(s) &v, a at <program>:1:1
  | - type operator application &v a at <program>:1:25
|]


  describe "type operator set with a non-operator" $ do

    let ty = trim [r|
forall &r. {&r, I32} I32 -> ()
|]

    it "does not kind check" $ runPretty (check QTypeT "<type>" ty) `shouldReturn` trim [r|
kind check error at <type>:1:17: type I32 is in a type operator set but is not a type operator
|]
