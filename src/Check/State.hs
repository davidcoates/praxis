{-# LANGUAGE TemplateHaskell #-}

module Check.State
  ( Constraint(..)
  , Constraints(..)
  , requirements
  , assumptions
  , emptyConstraints

  , TypeConEnv(..)
  , TypeVarEnv(..)
  , Storage(..)
  , StorageEnv(..)
  , KindState(..)
  , typeConEnv
  , typeSynonyms
  , storageEnv

  , ConEnv(..)
  , VarEnv(..)
  , InbuiltEnv(..)
  , Usage(..)
  , usedCount
  , readCount
  , TypeState(..)
  , conEnv
  , varEnv
  , inbuiltEnv
  , varRename
  , globalVars

  , Instance(..)
  , InstanceEnv(..)
  , State(..)
  , kindState
  , typeState
  , instanceEnv

  , emptyState
  ) where

import           Common
import           Stage
import           Term

import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import           Data.Set        (Set)
import qualified Data.Set        as Set


type family Constraint (s :: Stage) where
  Constraint TypedS = TypeConstraint
  Constraint KindedS = KindConstraint

data Constraints (s :: Stage) = Constraints
  { _requirements :: Set (Set (Annotated s (Constraint s)), Annotated s (Requirement (Constraint s)))
  -- ^ Each requirement, with the assumptions in scope where it arose.
  , _assumptions  :: Set (Annotated s (Constraint s))
  -- ^ The assumptions in scope.
  }

makeLenses ''Constraints

emptyConstraints :: Ord (Annotated s (Constraint s)) => Constraints s
emptyConstraints = Constraints
  { _requirements = Set.empty
  , _assumptions  = Set.empty
  }

type TypeConEnv = Map Name (Kinded Kind) -- ^ Type constructor environment

type TypeVarEnv = Map Name (Flavor, Kinded Kind) -- ^ Type variable environment

-- | How a value of a data type holds a value of one of its parameters.
data Storage = Inline | Indirect
  deriving Eq

type StorageEnv = Map Name [Storage] -- ^ Storage environment, by parameter

data KindState = KindState
  { _typeConEnv   :: TypeConEnv
  , _typeSynonyms :: Map Name (Kinded Type)
  , _storageEnv   :: StorageEnv
  }

makeLenses ''KindState

emptyKindState :: KindState
emptyKindState = KindState
  { _typeConEnv   = Map.empty
  , _typeSynonyms = Map.empty
  , _storageEnv   = Map.empty
  }

type ConEnv = Map Name (Typed QType) -- ^ Constructor environment

data Usage = Usage { _usedCount :: Int, _readCount :: Int }

makeLenses ''Usage

instance Semigroup Usage where
  u1 <> u2 = Usage { _usedCount = max (view usedCount u1) (view usedCount u2), _readCount = max (view readCount u1) (view readCount u2) }

instance Monoid Usage where
  mempty = Usage { _usedCount = 0, _readCount = 0 }

type VarEnv = Map Name (Usage, Typed QType) -- ^ Variable environment

type InbuiltEnv = Map Name (Inbuilt, Typed QType) -- ^ Inbuilt environment

data TypeState = TypeState
  { _conEnv     :: ConEnv
  , _varEnv     :: VarEnv
  , _inbuiltEnv :: InbuiltEnv
  , _varRename  :: Map Name Name
  , _globalVars :: Set Name
  }

makeLenses ''TypeState

emptyTypeState :: TypeState
emptyTypeState = TypeState
  { _conEnv     = Map.empty
  , _varEnv     = Map.empty
  , _inbuiltEnv = Map.empty
  , _varRename  = Map.empty
  , _globalVars = Set.empty
  }

data Instance = IsInstance | IsInstanceOnlyIf [Typed TypeConstraint]

type InstanceEnv = Map Name (Map TypeInstance ([Typed Type] -> Instance)) -- ^ Instance environment

data State = State
  { _kindState   :: KindState
  , _typeState   :: TypeState
  , _instanceEnv :: InstanceEnv
  }

makeLenses ''State

emptyState :: State
emptyState = State
  { _kindState = emptyKindState
  , _typeState = emptyTypeState
  , _instanceEnv = Map.empty
  }
