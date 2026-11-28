module Parse
  ( run
  ) where

import           Common
import           Introspect
import qualified Parse.Desugar
import qualified Parse.Parse
import qualified Parse.Tokenize
import           Praxis
import           Stage
import           Term


-- | A wrapper which runs tokenise, parse, desugar, and rewrite on the named input
run :: forall a. IsTerm a => String -> String -> Praxis (Annotated Bare a)
run name text = do
  context .= "parse"
  let topLevel = case termT :: TermT a of { ProgramT -> True; _ -> False }
  tokens <- Parse.Tokenize.run topLevel name text
  Parse.Parse.run tokens >>= Parse.Desugar.run
