module Common.Source
  ( Pos(..)
  , Source(..)
  , (<>)
  , Sourced
  , advance
  , spanned
  ) where

import           Common.Tag

import           Data.Char.WCWidth (wcwidth)
import           Data.Semigroup    (Semigroup (..))

data Pos = Pos { line :: Int, column :: Int } deriving (Eq, Ord)

data Source = Source { name :: String, start :: Pos, end :: Pos, input :: String }

instance Eq Source where
  s == t = (name s, start s, end s) == (name t, start t, end t)

instance Show Pos where
  show p = show (line p) ++ ":" ++ show (column p)

instance Show Source where
  show s = name s ++ ":" ++ show (start s)

instance Semigroup Source where
  s <> t = s { end = end t }

type Sourced a = Tag Source a

-- | The position after the character.
advance :: Char -> Pos -> Pos
advance c p = case c of
  '\t' -> p { column = tabStop (column p) } where tabStop = (+ 1) . (* 8) . (+ 1) . (`div` 8) . subtract 1
  '\n' -> Pos { line = line p + 1, column = 1 }
  _    -> p { column = column p + wcwidth c }

-- | The text the source spans, up to the end of its first line.
spanned :: Source -> String
spanned s = go (Pos { line = 1, column = 1 }) (input s) where
  go p (c:cs)
    | p < start s                             = go (advance c p) cs
    | p < end s && c `notElem` ("\r\n" :: String) = c : go (advance c p) cs
  go _ _ = []
