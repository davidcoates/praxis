module Stage
  ( Stage(..)
  , StageT(..)
  , IsStage(..)
  ) where


data Stage
  = BareS
  | KindedS
  | TypedS
  deriving Eq

data StageT (s :: Stage) where
  BareT   :: StageT BareS
  KindedT :: StageT KindedS
  TypedT  :: StageT TypedS

class IsStage (s :: Stage) where
  stageT :: StageT s

instance IsStage BareS where
  stageT = BareT

instance IsStage KindedS where
  stageT = KindedT

instance IsStage TypedS where
  stageT = TypedT
