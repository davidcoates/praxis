module Praxis
  ( Praxis
  , liftIOUnsafe
  , throw
  )
  where

import           Common


data PraxisState

type Praxis = ExceptT String (StateT PraxisState IO)

liftIOUnsafe :: IO a -> Praxis a

throw :: Pretty a => a -> Praxis b
