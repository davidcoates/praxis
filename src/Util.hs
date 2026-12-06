module Util
  ( parse
  , check
  , lower
  , eval
  , runWithPrelude

  , runPretty
  , runUnlabelled
  , runEvaluate

  , trim
  ) where

import qualified Check
import           Common
import qualified Eval
import           Inbuilts
import           Introspect
import qualified Lower
import qualified Parse
import           Praxis
import           Print
import           Stage
import           Term


parse :: forall a. IsTerm a => TermT a -> String -> String -> Praxis (Bare a)
parse _ name term = Parse.run name term :: Praxis (Bare a)

check :: forall a. IsTerm a => TermT a -> String -> String -> Praxis (Typed a)
check ty name term = parse ty name term >>= Check.run

lower :: forall a. IsTerm a => TermT a -> String -> String -> Praxis (Lower.Lowering a)
lower ty name term = check ty name term >>= Lower.run

eval :: forall a. IsTerm a => TermT a -> String -> String -> Praxis (Eval.Evaluation a)
eval ty name term = do
  lower <- lower ty name term
  case (ty, lower) of
    (ProgramT, prog)    -> Eval.run prog
    (ExpT, (prog, exp)) -> Eval.run prog >> Eval.run exp
    _                   -> error "Util.eval: unexpected term type"

runWithPrelude :: Praxis a -> IO (Either String a)
runWithPrelude c = runPraxis (importPrelude >> c) where
  importPrelude = do
    importInbuilts
    flags . silent .= True
    lower ProgramT "<prelude>" prelude
    flags . silent .= False

-- Helpers for tests

runPretty :: (IsTerm a, IsStage s) => Praxis (Annotated s a) -> IO String
runPretty = runWith (\x -> fold (pretty x))

runUnlabelled :: (IsTerm a, IsStage s) => Praxis (Annotated s a) -> IO String
runUnlabelled = runWith (\x -> fold (unlabelled x))

runEvaluate :: String -> String -> IO String
runEvaluate program exp = runWith show (eval ProgramT "<program>" program >> eval ExpT "<expression>" exp)

runWith :: (a -> String) -> Praxis a -> IO String
runWith show p = do
  result <- runWithPrelude (flags . silent .= True >> p)
  case result of
    Left error   -> return error
    Right result -> return (show result)

trim :: String -> String
trim = rtrim . ltrim where
  ltrim s = case s of
    ('\n':s) -> ltrim s
    s        -> s
  rtrim = reverse . ltrim . reverse
