module Check
  ( run
  ) where

import qualified Check.Kind.Check as Kind
import qualified Check.Type.Check as Type
import           Introspect
import           Praxis
import           Term


run :: IsTerm a => Bare a -> Praxis (Typed a)
run term = Kind.run term >>= Type.run
