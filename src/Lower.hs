{-# LANGUAGE TypeFamilies         #-}
{-# LANGUAGE UndecidableInstances #-}

module Lower
  ( run
  , Lowering
  ) where

import           Check.Type.Solve    (normalize)
import           Check.Type.State    (emptyTypeLocal)
import           Common
import           Introspect
import qualified Lower.Lift          as Lift
import qualified Lower.Linearize     as Linearize
import qualified Lower.Monomorphize  as Monomorphize
import           Praxis
import           Stage
import           Term

import           Control.Monad       (forM_, when)
import           Control.Monad.State (evalStateT)


type family Lowering a where
  Lowering Program = Annotated Lower Program
  Lowering Exp     = (Annotated Lower Program, Annotated Lower Exp)

run :: IsTerm a => Annotated TypeCheck a -> Praxis (Lowering a)
run term = case typeof (view value term) of
  ProgramT -> do
    prog <- Monomorphize.run term
    prog <- Lift.run prog
    prog <- Linearize.run prog
    assertNormalized prog
    return prog
  ExpT -> do
    (prog, exp) <- Monomorphize.run term
    prog        <- Lift.run prog
    (prog, exp) <- Lift.runExp prog exp
    prog        <- Linearize.run prog
    exp         <- Linearize.runExp exp
    assertNormalized prog
    assertNormalized exp
    return (prog, exp)

-- | Throws if a type annotating an expression or pattern is not normalized, i.e. a reference applies to a Copy type.
assertNormalized :: IsTerm a => Annotated Lower a -> Praxis ()
assertNormalized term = forM_ (extract (\x -> embedMonoid expType x <> embedMonoid patType x) term) $ \ty -> do
  ty' <- evalStateT (normalize ty) emptyTypeLocal
  when (ty /= ty') $ throw Lower ("unnormalized type " <> pretty ty <> ", normalizes to " <> pretty ty')
  where
    expType :: Annotated Lower Exp -> [Annotated TypeCheck Type]
    expType ((_, ty) :< _) = [ty]
    patType :: Annotated Lower Pat -> [Annotated TypeCheck Type]
    patType ((_, ty) :< _) = [ty]
