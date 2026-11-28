module Stage
  ( Stage(..)
  , StageT(..)
  , IsStage(..)
  ) where


data Stage
  = Bare
  | Kinded
  | Typed
  deriving Eq

data StageT (s :: Stage) where
  BareT   :: StageT Bare
  KindedT :: StageT Kinded
  TypedT  :: StageT Typed

class IsStage (s :: Stage) where
  stageT :: StageT s

instance IsStage Bare where
  stageT = BareT

instance IsStage Kinded where
  stageT = KindedT

instance IsStage Typed where
  stageT = TypedT
