{-# LANGUAGE QuasiQuotes #-}

module ParseSpec where

import           Control.Monad     (forM_)
import           Test.Hspec
import           Text.RawString.QQ

import           Introspect
import           Util


spec :: Spec
spec = do

  describe "simple expressions" $ do

    let expressions =
          [ ("1 + 2", "1 + 2")
          , ("1 + 2 + 3", "(1 + 2) + 3")
          , ("1 + 2 * 3", "1 + (2 * 3)")
          , ("1 - 2 - 3", "(1 - 2) - 3")
          , ("1 - - 2", "1 - (- 2)")
          , ("f x 1 + g y * z", "((f x) 1) + ((g y) * z)")
          , ("f x + f y + f z", "((f x) + (f y)) + (f z)")
          , ("(x, y, z)", "(x, (y, z))")
          , ("- 1 - - -x", "(-1) - (- (- x))")
          , ("n-1", "n - 1")
          , ("n -1", "n - 1")
          , ("if a then if b then c else d else e", "if a then (if b then c else d) else e")
          , ("a [ i ] + 1", "(a [ i ]) + 1")
          , ("a [ i ] == 0", "(a [ i ]) == 0")
          , ("! a [ i ]", "! (a [ i ])")
          , ("- a [ i ]", "- (a [ i ])")
          , ("fs [ 0 ] . g", "(fs [ 0 ]) . g")
          , ("a [ i ] <- x + 1", "a [ i ] <- (x + 1)")
          , ("a [ i ] <- b [ j ] == 0", "a [ i ] <- ((b [ j ]) == 0)")
          , ("a [ i ] <- f . g", "a [ i ] <- (f . g)")
          , ("a [ i ] [ j ] <- x", "(a [ i ]) [ j ] <- x")
          ]

    forM_ expressions $ \(a, b) -> do
      it (show a ++ " parses like " ++ show b) $ do
        x <- runPretty (parse ExpT "<expression>" a)
        y <- runPretty (parse ExpT "<expression>" b)
        x `shouldBe` y
      it (show a ++ " parses idempotently") $ do
        x <- runPretty (parse ExpT "<expression>" a)
        y <- runPretty (parse ExpT "<expression>" x)
        x `shouldBe` y


  describe "simple types" $ do

    let types =
          [ ("I32 -> I32 -> I32", "I32 -> (I32 -> I32)")
          , ("A B C", "(A B) C")
          , ("Maybe (Maybe a) -> Maybe b", "(Maybe (Maybe a)) -> (Maybe b)")
          , ("forall a b. (a, b)", "forall a b . ( a, b )")
          , ("forall &r. &r Array I32 -> ()", "forall &r . &r (Array I32) -> ()")
          , ("forall ?r. ?r Array I32 -> ()", "forall ?r . ?r (Array I32) -> ()")
          ]

    forM_ types $ \(a, b) -> do
      it (show a ++ " parses like " ++ show b) $ do
        a <- runPretty (parse QTypeT "<type>" a)
        b <- runPretty (parse QTypeT "<type>" b)
        a `shouldBe` b

    let types =
          [ "forall r &r. ()"
          , "forall r ?r. ()"
          , "forall r r. ()"
          , "forall &r &r. ()"
          , "forall ?r ?r. ()"
          , "forall &r ?r. ()"
          ]

    forM_ types $ \t -> do
      it (show t ++ " is not valid") $ do
        t' <- runPretty (check QTypeT "<type>" t)
        t' `shouldBe` "kind check error at <type>:1:1: type variables are not distinct"


  describe "do not ending in expression" $ do

    let program = trim [r|
foo = do
  let x = 1
  let y = 1
|]

    it "does not parse" $ runPretty (check ProgramT "<program>" program) `shouldReturn` "parse error at <program>:3:3: do block must end in an expression"


  describe "declaration after term declarations" $ do

    let program = [r|
x = 1
datatype Box a = Box a
rec
  f : I32 -> I32
  f n = n
  datatype List a = Nil () | Cons (a, List a)
|]

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
x = 1
datatype unboxed Box a = Box a
rec
  f : I32 -> I32 = \ n -> n
  datatype boxed List a = Nil ( ) | Cons ( a , List a )
|]


  describe "mixfix operators" $ do

    let program = [r|
implies : (Bool, Bool) -> Bool
implies (a, b) = b || not a

operator (_ --> _) = implies

iff : (Bool, Bool) -> Bool
iff (a, b) = (a && b) || (! a && ! b)

operator (_ <-> _) = iff where
  precedence below (_ --> _)

ifthenelse : (Bool, I32, I32) -> I32
ifthenelse (c, a, b) = if c then a else b

operator (_ <?> _ <:> _) = ifthenelse where
  precedence below (_ <-> _)
|]

    it "parses" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
implies : ( Bool , Bool ) -> Bool = \ ( a , b ) -> or ( b , not a )
iff : ( Bool , Bool ) -> Bool = \ ( a , b ) -> or ( and ( a , b ) , and ( not a , not b ) )
ifthenelse : ( Bool , I32 , I32 ) -> I32 = \ ( c , a , b ) -> if c then a else b
|]

    it "evals" $ do
      runEvaluate program "False <-> True <?> 1 <:> 0" `shouldReturn` "0"

    describe "ambiguous" $ do

      let program = [r|
operator (_ <:> _) = f
operator (_ <?> _) = g where
  precedence below (_ <:> _)
operator (_ <?> _ <:> _) = h where
  precedence below (_ <?> _)

x = 1 <?> 2 <:> 3
|]

      it "does not parse" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
parse error at <program>:8:5: ambiguous expression, could be g ( 1 , f ( 2 , 3 ) ) or h ( 1 , 2 , 3 )
|]


  describe "parse errors" $ do

    let program = trim [r|
x =
y = 5
|]

    it "does not parse" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
parse error at <program>:2:1: expected expression but found ';'
|]

    it "does not parse" $ runPretty (parse ProgramT "<program>" "") `shouldReturn` trim [r|
parse error: expected program but found EOF
|]

    describe "at a block closed by the end of input" $ do

      let program = trim [r|
x = case 1 of
  0 ->
|]

      it "does not parse" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
parse error at <program>:2:7: expected expression but found '}'
|]

    describe "in an operator expression" $ do

      it "does not parse" $ runPretty (parse ProgramT "<program>" "x = 1 + * 2") `shouldReturn` trim [r|
parse error at <program>:1:9: unexpected *
|]

      it "does not parse" $ runPretty (parse ProgramT "<program>" "x = 1 +") `shouldReturn` trim [r|
parse error at <program>:1:8: unexpected end of expression
|]


  describe "East Asian width" $ do

    let program = trim [r|x = "🟧" 🟧|]

    it "does not parse" $ runPretty (parse ProgramT "<program>" program) `shouldReturn` trim [r|
parse error at <program>:1:10: expected token but found '🟧'
|]
