module Parse.Tokenize.Tokenizer
  ( Tokenizer
  , expected
  , lookahead
  , match
  , run
  ) where

import           Common
import           Parse.Parser        (Parser (..))
import qualified Parse.Parser        as Parser (expected, lookahead, match, run)
import           Praxis              (Praxis, throw, throwAt)

import           Control.Applicative (Alternative (..))


newtype Tokenizer a = Tokenizer { runTokenizer :: Parser (Sourced Char) (Tag (Maybe Source) a) }

instance Functor Tokenizer where
  fmap f (Tokenizer t) = Tokenizer (fmap (fmap f) t)

instance Applicative Tokenizer where
  pure x = Tokenizer $ pure (pure x)
  (<*>) (Tokenizer s) (Tokenizer t) = Tokenizer $ (fmap (<*>) s) <*> t

instance Monad Tokenizer where
  Tokenizer t >>= f = Tokenizer $ t >>= \x -> (x *>) <$> runTokenizer (f (view value x))

instance Alternative Tokenizer where
  empty = Tokenizer empty
  Tokenizer a <|> Tokenizer b = Tokenizer (a <|> b)

expected :: String -> Tokenizer a
expected msg = Tokenizer (Parser.expected msg)

lookahead :: Tokenizer a -> Tokenizer a
lookahead = Tokenizer . Parser.lookahead . runTokenizer

match :: (Char -> Bool) -> Tokenizer Char
match p = Tokenizer $ over tag Just <$> Parser.match (p . view value)

run :: Pretty a => Tokenizer (Maybe a) -> String -> String -> Praxis [Sourced a]
run tokenizer name cs = all (sourced name cs) where
  all [] = pure []
  all cs = case Parser.run (runTokenizer tokenizer) cs of
    (Left e, []) -> throw $ "expected " <> pretty e <> " but found EOF"
    (Left e, (s :< t):_) -> throwAt (Just s) $ "expected " <> pretty e <> " but found '" <> pretty t <> "'"
    (Right (Just s :< Just x), cs) -> ((:) <$> pure (s :< x) <*> all cs)
    (Right (Nothing :< Just x), _) -> throw ("token consumed no input: " <> pretty x)
    (Right _, cs) -> all cs

sourced :: String -> String -> [Sourced Char]
sourced name text = sourced' Pos { line = 1, column = 1 } text where
  sourced' _ [] = []
  sourced' start (c:cs) = let end = advance c start in (Source name start end text :< c) : sourced' end cs
