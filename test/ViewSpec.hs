{-# LANGUAGE QuasiQuotes #-}

module ViewSpec where

import           Test.Hspec
import           Text.RawString.QQ

import           Introspect
import           Util


spec :: Spec
spec = do

  describe "polymorphic view pattern match (pair decomposition)" $ do

    let program = [r|
view : forall ?v a b. ?v (a, b) -> (?v b, ?v a)
view (x, y) = (y, x)
|]

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
view : forall ?v a b . ?v ( a , b ) -> ( ?v b , ?v a ) = \ ( x , y ) -> ( y , x )
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
view : forall ?v a b . ?v ( a , b ) -> ( ?v b , ?v a ) = \ ( [?v a] x , [?v b] y ) -> ( [?v b] y , [?v a] x )
|]


  describe "reference pattern match (pair decomposition)" $ do

    let program = [r|
first : forall &r. (&r String, I32) -> &r String
first (s, _) = s
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
first : forall &r . ( &r String , I32 ) -> &r String = \ ( [&r String] s , [I32] hole ) -> [&r String] s
|]


  describe "boxed references" $ do

    let program = trim [r|
datatype Box &v !a = Box &v !a

rec datatype List a = Nil () | Cons (a, List a)

box = Box "x"
|]

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
datatype unboxed Box &v !a = Box &v !a
rec
  datatype boxed List a = Nil ( ) | Cons ( a , List a )
box = Box "x"
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
datatype unboxed Box &v !a = [forall &v !a . &v !a -> Box &v !a] Box &v !a
rec
  datatype boxed List a = [forall a . ( ) -> List a] Nil ( ) | [forall a . ( a , List a ) -> List a] Cons ( a , List a )
box = [&'static String -> Box &'static String] Box [&'static String] "x"
|]

    -- TODO should also try with ? instead of &
    describe "construct with non-reference" $

      it "does not type check" $ do
        runPretty (check ProgramT "<program>" program >> check ExpT "<expression>" "let xs = Cons (1, Cons (2, Cons (3, Nil ()))) in Box xs") `shouldReturn` trim [r|
type check error: unable to satisfy: ref @
  | derived from: List I32 <: List I32
  | primary cause: application Box xs at <expression>:1:50
  | secondary causes:
  | - binding xs = Cons (1, Cons (2, Cons (3, Nil ()))) at <expression>:1:5
  | - application Cons (1, Cons (2, Cons (3, Nil ()))) at <expression>:1:10
|]

    describe "construct with reference" $

      it "type checks" $ do
        runPretty (check ProgramT "<program>" program >> check ExpT "<expression>" [r|
do
  let xs = Cons (1, Cons (2, Cons (3, Nil ())))
  read xs in do
    Box xs
    () -- Note, Box xs can't escape the read
|]) `shouldReturn` "[( )] let [List I32] xs = [( I32 , List I32 ) -> List I32] Cons ( [I32] 1 , [( I32 , List I32 ) -> List I32] Cons ( [I32] 2 , [( I32 , List I32 ) -> List I32] Cons ( [I32] 3 , [( ) -> List I32] Nil [( )] ( ) ) ) ) in read xs in [( )] [&'l0 List I32 -> Box &'l0 ( List I32 )] Box [&'l0 List I32] xs seq [( )] ( )"


  describe "one view for several arguments" $ do

    let program = trim [r|
rec datatype List a = Nil () | Cons (a, List a)

-- TODO this ought to be a no-op for value views
rec
  copy : forall ?v a. ?v List a -> List (?v a)
  copy = cases
    Nil ()       -> Nil ()
    Cons (x, xs) -> Cons (x, copy xs)

rec
  concat : forall ?v a. (?v List a, ?v List a) -> List (?v a)
  concat = cases
    (Nil (), ys) -> copy ys
    (Cons (x, xs), ys) -> Cons (x, concat (xs, ys))

operator (_ ++ _) = concat where
  left associative
|]

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
rec
  datatype boxed List a = Nil ( ) | Cons ( a , List a )
rec
  copy : forall ?v a . ?v List a -> List ( ?v a ) = \ arg -> case arg of
    Nil ( ) -> Nil ( )
    Cons ( x , xs ) -> Cons ( x , copy xs )
rec
  concat : forall ?v a . ( ?v List a , ?v List a ) -> List ( ?v a ) = \ arg -> case arg of
    ( Nil ( ) , ys ) -> copy ys
    ( Cons ( x , xs ) , ys ) -> Cons ( x , concat ( xs , ys ) )
|]

    it "type checks" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
rec
  datatype boxed List a = [forall a . ( ) -> List a] Nil ( ) | [forall a . ( a , List a ) -> List a] Cons ( a , List a )
rec
  copy : forall ?v a . ?v List a -> List ( ?v a ) = \ [?v List a] arg -> [List ( ?v a )] case [?v List a] arg of
    [?v List a] Nil [( )] ( ) -> [( ) -> List ( ?v a )] Nil [( )] ( )
    [?v List a] Cons ( [?v a] x , [?v List a] xs ) -> [( ?v a , List ( ?v a ) ) -> List ( ?v a )] Cons ( [?v a] x , [?v List a -> List ( ?v a )] copy [?v List a] xs )
rec
  concat : forall ?v a . ( ?v List a , ?v List a ) -> List ( ?v a ) = \ [( ?v List a , ?v List a )] arg -> [List ( ?v a )] case [( ?v List a , ?v List a )] arg of
    ( [?v List a] Nil [( )] ( ) , [?v List a] ys ) -> [?v List a -> List ( ?v a )] copy [?v List a] ys
    ( [?v List a] Cons ( [?v a] x , [?v List a] xs ) , [?v List a] ys ) -> [( ?v a , List ( ?v a ) ) -> List ( ?v a )] Cons ( [?v a] x , [( ?v List a , ?v List a ) -> List ( ?v a )] concat ( [?v List a] xs , [?v List a] ys ) )
|]

    it "evals" $ do

      runEvaluate program [r|
do
  let xs = Cons (1, Cons (2, Cons (3, Nil ())))
  let ys = Cons (4, Cons (5, Cons (6, Nil ())))
  xs ++ ys
|] `shouldReturn` "Cons (1, Cons (2, Cons (3, Cons (4, Cons (5, Cons (6, Nil ()))))))"

      runEvaluate program [r|
do
  let xs = Cons (1, Cons (2, Cons (3, Nil ())))
  let ys = Cons (4, Cons (5, Cons (6, Nil ())))
  &xs ++ ys
|] `shouldReturn` "type check error: unable to satisfy: @ ~ { &'l0 , ?^v12 }\n  | derived from: ( &'l0 List I32 , List I32 ) <: ( { &'l0 , ?^v12 } List I32 , { &'l0 , ?^v12 } List I32 )\n  | primary cause: application &xs ++ ys at <expression>:5:3\n  | secondary causes:\n  | - binding xs = Cons (1, Cons (2, Cons (3, Nil ()))) at <expression>:3:7\n  | - application Cons (1, Cons (2, Cons (3, Nil ()))) at <expression>:3:12\n  | - binding ys = Cons (4, Cons (5, Cons (6, Nil ()))) at <expression>:4:7\n  | - application Cons (4, Cons (5, Cons (6, Nil ()))) at <expression>:4:12"

      runEvaluate program [r|
do
  let xs = Cons (1, Cons (2, Cons (3, Nil ())))
  let ys = Cons (4, Cons (5, Cons (6, Nil ())))
  xs ++ &ys
|] `shouldReturn` "type check error: unable to satisfy: &'l0 <: @\n  | derived from: ( List I32 , &'l0 List I32 ) <: ( List I32 , List I32 )\n  | primary cause: application xs ++ &ys at <expression>:5:3\n  | secondary causes:\n  | - binding xs = Cons (1, Cons (2, Cons (3, Nil ()))) at <expression>:3:7\n  | - application Cons (1, Cons (2, Cons (3, Nil ()))) at <expression>:3:12\n  | - binding ys = Cons (4, Cons (5, Cons (6, Nil ()))) at <expression>:4:7\n  | - application Cons (4, Cons (5, Cons (6, Nil ()))) at <expression>:4:12"

      runEvaluate program [r|
do
  let xs = Cons (1, Cons (2, Cons (3, Nil ())))
  let ys = Cons (4, Cons (5, Cons (6, Nil ())))
  &xs ++ &ys
|] `shouldReturn` "Cons (1, Cons (2, Cons (3, Cons (4, Cons (5, Cons (6, Nil ()))))))"


  describe "read safety" $ do

    let program = trim [r|
rec datatype List a = Nil () | Cons (a, List a)

x = Cons (1, Cons (2, Cons (3, Nil ())))

y = read x in (1, x)

|]

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
rec
  datatype boxed List a = Nil ( ) | Cons ( a , List a )
x = Cons ( 1 , Cons ( 2 , Cons ( 3 , Nil ( ) ) ) )
y = read x in ( 1 , x )
|]

    it "does not type check" $ runPretty (check ProgramT "<program>" program) `shouldReturn` trim [r|
type check error: unable to satisfy: 'l0 ∉ lifetimes ( I32 , &'l0 List I32 )
  | primary cause: read of x at <program>:5:5
  | secondary causes:
  | - application Cons (1, Cons (2, Cons (3, Nil ()))) at <program>:3:5
  | - application Cons (2, Cons (3, Nil ())) at <program>:3:14
  | - integer literal 1 at <program>:3:11
  | - integer literal 1 at <program>:5:16
|]
