module Common.Source
  ( Pos(..)
  , Source(..)
  , (<>)
  , Sourced
  ) where

import           Common.Tag

import           Data.Semigroup (Semigroup (..))

data Pos = Pos { line :: Int, column :: Int } deriving (Eq, Ord)

data Source = Source { start :: Pos, end :: Pos }
  deriving (Eq, Ord)

instance Show Pos where
  show p = show (line p) ++ ":" ++ show (column p)

instance Show Source where
  show = show . start

instance Semigroup Source where
  s <> t = Source { start = start s, end = end t }

type Sourced a = Tag Source a
