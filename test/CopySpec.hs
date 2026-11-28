{-# LANGUAGE QuasiQuotes #-}

module CopySpec where

import           Test.Hspec
import           Text.RawString.QQ

import           Introspect
import           Util


spec :: Spec
spec = do

  describe "assumption reduction" $ do

    let program = [r|
copy : forall a | (a, a) : Copy. a -> (a, a)
copy x = (x, x)
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
copy : forall a | ( a , a ) : Copy . a -> ( a , a ) = \ [a] x -> ( [a] x , [a] x )
|]

    describe "with a concrete component" $ do

      let program = [r|
copy : forall a | (I32, a) : Copy. a -> (a, a)
copy x = (x, x)
|]

      it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
copy : forall a | ( I32 , a ) : Copy . a -> ( a , a ) = \ [a] x -> ( [a] x , [a] x )
|]


  describe "redundant constraint" $ do

    let program = [r|
f : forall a | I32 : Copy. a -> a
f x = x
|]

    it "does not type check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
type check error at <program>:2:16: redundant constraint: I32 : Copy
|]

    describe "on a reference" $ do

      let program = [r|
f : forall &r a | &r a : Copy. &r a -> &r a
f x = x
|]

      it "does not type check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
type check error at <program>:2:19: redundant constraint: &r a : Copy
|]


  describe "false constraint" $ do

    describe "is not assumed outside its function" $ do

      let program = [r|
f : forall a | Array I32 : Copy. a -> a
f x = x

g : Array I32 -> (Array I32, Array I32)
g x = (x, x)
|]

      it "does not type check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
type check error: unable to satisfy: Array I32 : Copy
  | primary cause: variable x used more than once at <program>:6:11
  | secondary cause: function g with signature Array I32 -> (Array I32, Array I32) at <program>:5:1
|]


  describe "smuggled constraint" $ do

    let program = [r|
f : forall a. a -> ((a, a), ())
f x = g (x, ()) where
  g : forall b | a : Copy. (a, b) -> ((a, a), b)
  g (x, y) = ((x, x), y)
|]

    it "does not type check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
type check error: unable to satisfy: a : Copy
  | primary cause: specialization of g at <program>:3:7
|]


  describe "reference views" $ do

    describe "can be copied" $ do

      let program = [r|
f : forall &r a. &r a -> (&r a, &r a)
f x = (x, x)
|]

      it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
f : forall &r a . &r a -> ( &r a , &r a ) = \ [&r a] x -> ( [&r a] x , [&r a] x )
|]


  describe "generic views" $ do

    describe "can be copied if the underlying type can be copied" $ do

      let program = [r|
f : forall ?r a | a : Copy . ?r a -> (?r a, ?r a)
f x = (x, x)
|]

      it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
f : forall ?r a | a : Copy . a -> ( a , a ) = \ [a] x -> ( [a] x , [a] x )
|]

    describe "can be copied if the view can be copied" $ do

      let program = [r|
f : forall ?r a | ?r a : Copy . ?r a -> (?r a, ?r a)
f x = (x, x)
|]

      it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
f : forall ?r a | ?r a : Copy . ?r a -> ( ?r a , ?r a ) = \ [?r a] x -> ( [?r a] x , [?r a] x )
|]

    describe "can not be copied if the underlying type can not be copied" $ do

      let program = [r|
f : forall ?r a. ?r a -> (?r a, ?r a)
f x = (x, x)
|]

      it "does not type check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
type check error: unable to satisfy: a : Copy
  | derived from: ?r a : Copy
  | primary cause: variable x used more than once at <program>:3:11
  | secondary cause: function f with signature forall ?r a. ?r a -> (?r a, ?r a) at <program>:2:1
|]

  describe "boxed type" $ do

    describe "can not be copied" $ do

      describe "no copy constraint" $ do

        let program = [r|
datatype boxed Boxed a = Boxed a

copy : forall a . Boxed a -> (Boxed a, Boxed a)
copy x = (x, x)
|]

        it "does not type check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
type check error: unable to satisfy: Boxed a : Copy
  | primary cause: variable x used more than once at <program>:5:14
  | secondary cause: function copy with signature forall a . Boxed a -> (Boxed a, Boxed a) at <program>:4:1
|]

      describe "trivial copy constraint" $ do

        let program = [r|
datatype boxed Boxed a = Boxed a

copy : forall a | Boxed a : Copy . Boxed a -> (Boxed a, Boxed a)
copy x = (x, x)

foo = copy (Boxed 1)
|]

        it "does not type check" $ runPretty (check ProgramT "<program>" program)  `shouldReturn` trim [r|
type check error: unable to satisfy: Boxed I32 : Copy
  | primary cause: specialization of copy at <program>:7:7
|]

      describe "reduced copy constraint" $ do

        let program = [r|
datatype boxed Boxed a = Boxed a

copy : forall a | a : Copy . Boxed a -> (Boxed a, Boxed a)
copy x = (x, x)
|]

        it "does not type check" $ runPretty (check ProgramT "<program>" program)  `shouldReturn` trim [r|
type check error: unable to satisfy: Boxed a : Copy
  | primary cause: variable x used more than once at <program>:5:14
  | secondary cause: function copy with signature forall a | a : Copy . Boxed a -> (Boxed a, Boxed a) at <program>:4:1
|]

  describe "unboxed type" $ do

    describe "can be copied when components can be copied" $ do

      describe "no copy constraint" $ do

        let program = [r|
datatype unboxed Unboxed a b = Unboxed (a, b)

copy : forall a b . Unboxed a b -> (Unboxed a b, Unboxed a b)
copy x =  (x, x)
|]

        it "does not type check" $ runPretty (check ProgramT "<program>" program)  `shouldReturn` trim [r|
type check error: unable to satisfy: a : Copy
  | derived from: Unboxed a b : Copy
  | primary cause: variable x used more than once at <program>:5:15
  | secondary cause: function copy with signature forall a b . Unboxed a b -> (Unboxed a b, Unboxed a b) at <program>:4:1
|]

      describe "trivial copy constraint" $ do

        let program = [r|
datatype unboxed Unboxed a b = Unboxed (a, b)

copy : forall a b | Unboxed a b : Copy. Unboxed a b -> (Unboxed a b, Unboxed a b)
copy x = (x, x)

foo = copy (Unboxed (1, 'c'))
|]

        it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
datatype unboxed Unboxed a b = [forall a b . ( a , b ) -> Unboxed a b] Unboxed ( a , b )
copy : forall a b | Unboxed a b : Copy . Unboxed a b -> ( Unboxed a b , Unboxed a b ) = \ [Unboxed a b] x -> ( [Unboxed a b] x , [Unboxed a b] x )
foo = [Unboxed I32 Char -> ( Unboxed I32 Char , Unboxed I32 Char )] copy ( [( I32 , Char ) -> Unboxed I32 Char] Unboxed ( [I32] 1 , [Char] 'c' ) )
|]

      describe "reduced copy constraint" $ do

        let program = [r|
datatype unboxed Unboxed a b = Unboxed (a, b)

copy : forall a b | a : Copy, b : Copy . Unboxed a b -> (Unboxed a b, Unboxed a b)
copy x = (x, x)

foo = copy (Unboxed (1, 'c'))
|]

        it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
datatype unboxed Unboxed a b = [forall a b . ( a , b ) -> Unboxed a b] Unboxed ( a , b )
copy : forall a b | a : Copy , b : Copy . Unboxed a b -> ( Unboxed a b , Unboxed a b ) = \ [Unboxed a b] x -> ( [Unboxed a b] x , [Unboxed a b] x )
foo = [Unboxed I32 Char -> ( Unboxed I32 Char , Unboxed I32 Char )] copy ( [( I32 , Char ) -> Unboxed I32 Char] Unboxed ( [I32] 1 , [Char] 'c' ) )
|]
