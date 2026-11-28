{-# LANGUAGE TemplateHaskell #-}

module Praxis
  ( Praxis
  , PraxisState

  , abort
  , warn
  , warnAt
  , throw
  , throwAt

  , try

  , runPraxis

  -- | Lift an IO computation to the Praxis monad
  , liftIO
  , liftIOUnsafe

  -- | Flag lenses
  , debug
  , silent

  -- | Praxis lenses
  , flags
  , fresh
  , parseState
  , checkState
  , lowerState
  , evalState
  , mainName
  , context

  , freshKindUni
  , freshRef
  , freshTypeUni
  , freshVar

  , clearTerm
  , ifFlag
  , display
  )
  where

import qualified Check.State                  as Check
import           Common
import qualified Eval.State                   as Eval
import qualified Lower.State                  as Lower
import qualified Parse.State                  as Parse
import           Print
import           Stage
import           Term

import           Control.Applicative          (empty, liftA2)
import           Control.Concurrent
import           Control.Lens                 (Lens', makeLenses, traverseOf)
import           Control.Monad.Trans.Class    (MonadTrans (..))
import qualified Control.Monad.Trans.State    as State (get, modify, put)
import           Data.Map.Strict              (Map)
import qualified Data.Map.Strict              as Map
import           Data.Maybe                   (fromMaybe)
import qualified Data.Monoid.Colorful         as Colored
import           Introspect
import qualified System.Console.Terminal.Size as Terminal


data Flags = Flags
  { _debug  :: Bool
  , _silent :: Bool -- silence IO (for tests, and for internal runs which are guaranteed not to throw / use IO)
  } deriving (Show)

data Fresh = Fresh
  { _freshKindUnis      :: [String]
  , _freshRefs          :: [String]
  , _freshTypeUniPlains :: [String]
  , _freshTypeUniRefs   :: [String]
  , _freshTypeUniValues :: [String]
  , _freshTypeUniViews  :: [String]
  , _freshVars          :: Map String Int
  }

data PraxisState = PraxisState
  { _flags      :: Flags
  , _fresh      :: Fresh
  , _parseState :: Parse.State
  , _checkState :: Check.State
  , _lowerState :: Lower.State
  , _evalState  :: Eval.State
  , _mainName   :: Maybe Name
  , _context    :: String
  -- ^ The running pass, which labels errors, warnings and debug output.
  }

type Praxis = ExceptT String (StateT PraxisState IO)

defaultFlags :: Flags
defaultFlags = Flags { _debug = False, _silent = False }

defaultFresh = Fresh
  { _freshKindUnis      = map (("^k"++) . show) [0..]
  , _freshRefs          = map (("'l"++) . show) [0..]
  , _freshTypeUniPlains = map (("^t"++) . show) [0..]
  , _freshTypeUniRefs   = map (("^r"++) . show) [0..]
  , _freshTypeUniValues = map (("^s"++) . show) [0..]
  , _freshTypeUniViews  = map (("^v"++) . show) [0..]
  , _freshVars          = Map.empty
  }

emptyState :: PraxisState
emptyState = PraxisState
  { _flags      = defaultFlags
  , _fresh      = defaultFresh
  , _parseState = Parse.emptyState
  , _checkState = Check.emptyState
  , _lowerState = Lower.emptyState
  , _evalState  = Eval.emptyState
  , _mainName   = Nothing
  , _context    = error "no context for an error, warning or debug output"
  }

makeLenses ''Flags
makeLenses ''Fresh
makeLenses ''PraxisState

-- | Fail with an error message.
abort :: Colored String -> Praxis b
abort err = ExceptT (return (Left (fold err)))

-- <context> <message> at <src>
format :: Maybe Source -> Colored String -> Praxis (Colored String)
format src message = do
  name <- use context
  let contextMessage = Colored.Value name <> " " <> message
  return $ case src of
    Nothing  -> contextMessage
    Just src -> contextMessage <> " at " <> Colored.Style Bold (Colored.Value (show src))

warnAt :: Pretty a => Maybe Source -> a -> Praxis ()
warnAt src x = (`ifFlag` debug) $ do
  msg <- format src (Colored.Style Bold (Colored.Fg Yellow ("warning" :: Colored String)))
  displayLn $ msg <> ": " <> pretty x

warn :: Pretty a => a -> Praxis ()
warn = warnAt Nothing

throwAt :: Pretty a => Maybe Source -> a -> Praxis b
throwAt src x = do
  msg <- format src (Colored.Style Bold (Colored.Fg Red ("error" :: Colored String)))
  abort $ msg <> ": " <> pretty x

throw :: Pretty a => a -> Praxis b
throw = throwAt Nothing

display :: Pretty a => String -> a -> Praxis ()
display info x = do
  msg <- format Nothing (Colored.Fg White (Colored.Bg Green (Colored.Style Bold (Colored.Value info))))
  displayLn msg
  displayLn $ pretty x

displayLn :: Colored String -> Praxis ()
displayLn msg = unlessSilent $ do
  t <- liftIO $ Colored.getTerm
  liftIO $ Colored.printColoredS t $ msg <> "\n"

clearTerm :: Praxis ()
clearTerm = unlessSilent $ liftIO $ do
  putStrLn ""
  Terminal.size >>= \case
    Just (Terminal.Window _ w) -> putStrLn $ replicate w '='
    Nothing                    -> pure ()

-- | Run a computation, restoring the state if it fails.
try :: Praxis a -> Praxis (Either String a)
try p = do
  s <- lift State.get
  (x, t) <- liftIO $ runPraxis' p s
  case x of
    Left e  -> lift (State.put s) >> return (Left e)
    Right y -> lift (State.put t) >> return (Right y)

unlessSilent :: Praxis () -> Praxis ()
unlessSilent c = do
  s <- use (flags . silent)
  if s then pure () else c

liftIO :: IO a -> Praxis a
liftIO io = do
  s <- use (flags . silent)
  if s then error "attempted IO in silent mode" else lift (lift io)

liftIOUnsafe :: IO a -> Praxis a
liftIOUnsafe io = lift (lift io)

runPraxis' :: Praxis a -> PraxisState -> IO (Either String a, PraxisState)
runPraxis' = runStateT . runExceptT

runPraxis :: Praxis a -> IO (Either String a)
runPraxis c = fst <$> runPraxis' c emptyState

ifFlag :: Praxis () -> Lens' Flags Bool -> Praxis ()
ifFlag c f = use (flags . f) >>= (flip when) c

freshKindUni :: Praxis (Annotated Kinded Kind)
freshKindUni = do
  (k:ks) <- use (fresh . freshKindUnis)
  fresh . freshKindUnis .= ks
  return (unsourced (KindUni (mkName k)))

freshRef :: Praxis (Annotated Typed Type)
freshRef = do
  (l:ls) <- use (fresh . freshRefs)
  fresh . freshRefs .= ls
  return $ unsourced (TypeRef (mkName l))

freshTypeUni :: Flavor -> Praxis (Annotated Typed Type)
freshTypeUni f = case f of
  Plain -> freshTypeUni' freshTypeUniPlains KindType
  Ref   -> freshTypeUni' freshTypeUniRefs   KindRef
  Value -> freshTypeUni' freshTypeUniValues KindType
  View  -> freshTypeUni' freshTypeUniViews  KindView
  where
    freshTypeUni' :: Lens' Fresh [String] -> (Kind Typed) -> Praxis (Annotated Typed Type)
    freshTypeUni' freshTypeUnis kind = do
      (x:xs) <- use (fresh . freshTypeUnis)
      fresh . freshTypeUnis .= xs
      return (unsourced (TypeUni f (mkName x)))

freshVar :: Name -> Praxis Name
freshVar (Name s _) = do
  m <- use (fresh . freshVars)
  let i = Map.findWithDefault 1 s m
  fresh . freshVars .= Map.insert s (i+1) m
  return (Name s (Unique i))
