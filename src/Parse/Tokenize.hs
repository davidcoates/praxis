module Parse.Tokenize
  ( run
  ) where

import           Common                   hiding (asum)
import           Parse.Tokenize.Tokenizer hiding (run)
import qualified Parse.Tokenize.Tokenizer as Tokenizer (run)
import           Parse.Tokenize.Unlayout
import           Praxis
import           Term                     (Flavor (..), Lit (..), charEscapes)
import           Token

import           Control.Applicative      (Alternative (..))
import           Data.Char                (chr, digitToInt, isHexDigit)
import qualified Data.Map.Strict          as Map
import           Data.Maybe               (fromJust)

run :: Bool -> String -> String -> Praxis [Sourced Token]
run topLevel name text = do
  tokens <- Tokenizer.run token name text
  display "tokens" (separate " " (map (view value) tokens)) `ifFlag` debug
  let tokens' = unlayout topLevel tokens
  display "tokens with layout" (separate " " (map (view value) tokens')) `ifFlag` debug
  return tokens'

-- Helper functions
consume :: Tokenizer Char
consume = match (const True)

char :: Char -> Tokenizer Char
char c = match (== c)

isDigit = (`elem` ['0'..'9'])
isSpace = (`elem` (" \t" :: [Char]))
isAlphaNum c = isLower c || isUpper c || isDigit c
isLetter c = c `elem` ("_\'" :: [Char]) || isAlphaNum c
isNewline = (`elem` ("\r\n\f" :: [Char]))

token :: Maybe Token -> Tokenizer (Maybe Token)
token prev = (whitespace *> pure Nothing) <|> (Just <$> (special <|> literal prev <|> upper <|> lower <|> symbol)) <|> expected "token"

whitespace :: Tokenizer ()
whitespace = newline <|> space <|> comment where
  newline = match isNewline *> pure ()
  space = match isSpace *> pure ()
  comment = lookahead (char '-' *> char '-' *> match (not . isSymbol)) *> many (match (not . isNewline)) *> pure ()

special :: Tokenizer Token
special = Special <$> match (`elem` ("{}(),`_" :: [Char]))

literal :: Maybe Token -> Tokenizer Token
literal prev = intLiteral prev <|> charLiteral <|> stringLiteral

intLiteral :: Maybe Token -> Tokenizer Token
intLiteral prev = lookahead (match isDigit <|> sign *> match isDigit) *> (Lit . Integer <$> decimal) where
  sign = match (\c -> signed && c `elem` ("-+" :: [Char]))
  -- A sign directly after an operand is not part of the literal
  signed = case prev of
    Just (Ident _ _)   -> False
    Just (Lit _)       -> False
    Just (Special ')') -> False
    _                  -> True
  decimal :: Tokenizer Integer
  decimal = build <$> consume <*> many (match isDigit)
  build :: Char -> [Char] -> Integer
  build '+' ns = read ns
  build '-' ns = negate (read ns)
  build n   ns = read (n:ns)

-- | An escape sequence. @wrap@ turns the character a sequence stands for into the result, and @own@ are the sequences
-- only this kind of literal has.
escape :: (Char -> a) -> [(Char, a)] -> Tokenizer a
escape wrap own = char '\\' *> (named <|> wrap <$> unicode <|> expected "escape sequence") where
  seqs = own ++ map (over second wrap) charEscapes
  named = (\c -> fromJust (c `lookup` seqs)) <$> match (`elem` map fst seqs)
  unicode = char 'u' *> (char '{' <|> expected "'{'") *> codePoint <* (char '}' <|> expected "'}'")
  codePoint = do
    n <- lookahead hex
    if n <= 0x10FFFF then chr (fromInteger n) <$ hex else expected "code point at most 10ffff"
  hex = foldl (\n d -> 16 * n + toInteger (digitToInt d)) 0 <$> (some (match isHexDigit) <|> expected "code point")

charLiteral :: Tokenizer Token
charLiteral = char '\'' *> ((Lit . Char <$> inner) <* char '\'' <|> expected "unterminated character literal") where
  inner :: Tokenizer Char
  inner = escape id [] <|> match (/= '\'')

stringLiteral :: Tokenizer Token
stringLiteral = char '"' *> ((Lit . String <$> inner) <* char '"' <|> expected "unterminated string literal") where
  inner :: Tokenizer String
  inner = concat <$> many (escape (:[]) [('&', "")] <|> ((:[]) <$> match (/= '"')))

keywordMap :: Map.Map String Keyword
keywordMap = Map.fromList [ (keywordString kw, kw) | kw <- [minBound..maxBound] ]

toToken :: String -> Token
toToken str = maybe (Ident Plain str) Keyword (Map.lookup str keywordMap)

upper :: Tokenizer Token
upper = toToken <$> ((:) <$> match isUpper <*> many (match isLetter))

lower :: Tokenizer Token
lower =
  toToken <$> lower' <|>
  lookahead (flavor *> match isLower) *> (Ident <$> flavor <*> lower') where
    lower' :: Tokenizer String
    lower' = (:) <$> match isLower <*> many (match isLetter)
    flavor :: Tokenizer Flavor
    flavor =
      char '&' *> pure Ref   <|>
      char '!' *> pure Value <|>
      char '?' *> pure View

symbol :: Tokenizer Token
symbol = toToken <$> some (match isSymbol)
