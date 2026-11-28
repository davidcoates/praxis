{-# LANGUAGE TemplateHaskell      #-}
{-# LANGUAGE TypeFamilies         #-}
{-# LANGUAGE UndecidableInstances #-}

module Lower.State
  ( Lowering
  , State(..)
  , specializations
  , dataSpecializations
  , polyDecls
  , polyDataDecls
  , conToDataType
  , emptyState
  ) where

import           Common
import           Stage
import           Term

import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map


type family Lowering a where
  Lowering Program = Annotated Typed Program
  Lowering Exp     = (Annotated Typed Program, Annotated Typed Exp)

data State = State
  { _specializations     :: Map (Name, [Annotated Typed Type]) Name
  -- ^ Maps (polymorphic function or constructor name, concrete type args) to the generated monomorphic name.
  , _dataSpecializations :: Map (Name, [Annotated Typed Type]) Name
  -- ^ Maps (polymorphic data type name, concrete type args) to the generated monomorphic data type name.
  , _polyDecls           :: Map Name (Annotated Typed DeclTerm)
  -- ^ Source definitions of top-level polymorphic functions, for on-demand specialization.
  , _polyDataDecls       :: Map Name (Annotated Typed DeclType)
  -- ^ Polymorphic DeclTypeData declarations keyed by data type name.
  , _conToDataType       :: Map Name Name
  -- ^ Maps each constructor name to its owning data type name.
  }

makeLenses ''State

emptyState :: State
emptyState = State
  { _specializations     = Map.empty
  , _dataSpecializations = Map.empty
  , _polyDecls           = Map.empty
  , _polyDataDecls       = Map.empty
  , _conToDataType       = Map.empty
  }
