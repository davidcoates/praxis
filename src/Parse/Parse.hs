module Parse.Parse
  ( run
  ) where

import           Common
import           Introspect
import           Parse.Parse.Parser (parse)
import           Praxis
import           Print              ()
import           Term
import           Token


run :: IsTerm a => [Sourced Token] -> Praxis (Bare a)
run tokens = do
  term <- parse tokens
  display "parsed term" term `ifFlag` debug
  return term
