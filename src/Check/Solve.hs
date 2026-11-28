{-# LANGUAGE ImpredicativeTypes #-}

module Check.Solve
  ( Resolver
  , Disambiguating
  , Normalizer
  , Subgoal(..)
  , Reduction(..)
  , Reducer
  , solve

  , contradiction
  , skip
  , solution
  , subgoals
  , tautology
  ) where

import           Check.State          (Constraint (..), Constraints,
                                       assumptions, requirements)
import           Common
import           Control.Monad        (foldM)
import           Data.Maybe           (isJust)
import           Data.Monoid          (Any (..))
import qualified Data.Monoid.Colorful as Colored
import qualified Data.Set             as Set
import           Introspect
import           Praxis
import           Print                ()
import           Stage
import           Term


type Resolver s = forall a. IsTerm a => Annotated s a -> Maybe (Annotated s a)

-- | A function that rewrites a term monadically after a solution is found.
type Normalizer m s = forall a. IsTerm a => Annotated s a -> m (Annotated s a)

type Solution m s = (Resolver s, Normalizer m s)

data Subgoal s = Subgoal (Annotated s (Constraint s)) | Implies (Annotated s (Constraint s)) (Annotated s (Constraint s))

data Reduction m s = Contradiction | Progress (Maybe (Solution m s)) [Subgoal s] | Skip

-- | A constraint reducer running in monad m.
type Reducer m s = Annotated s (Constraint s) -> m (Reduction m s)

type Disambiguating a = Bool -> a

contradiction :: Reduction m s
contradiction = Contradiction

skip :: Reduction m s
skip = Skip

solution :: Solution m s -> Reduction m s
solution x = Progress (Just x) []

subgoals :: [Subgoal s] -> Reduction m s
subgoals x = Progress Nothing x

tautology :: Reduction m s
tautology = Progress Nothing []

-- Note: Goal definition is split like this for "deriving" to work.
data TreeT c = Branch c [TreeT c] | Assume c (TreeT c)
  deriving (Functor, Foldable, Traversable)

type Tree s = TreeT (Annotated s (Constraint s))

data GoalT x c = Goal x (TreeT c)
  deriving (Functor, Foldable, Traversable)

type Crumb s = (Maybe Source, Annotation s (Requirement (Constraint s)))

type Crumbs s = [Crumb s]

-- Note: Goal definition is split like this for "deriving" to work.
type Goal s = GoalT (Crumbs s) (Annotated s (Constraint s))

instance Pretty c => Pretty (TreeT c) where
  pretty (Branch c [])  = pretty c
  pretty (Branch c cs)  = pretty c <> " (" <> separate ", " cs <> ")" where
  pretty (Assume c1 c2) = pretty c1 <> " --> " <> pretty c2

instance Pretty (TreeT c) => Pretty (GoalT x c) where
  pretty (Goal _ tree) = pretty tree

-- | Solves the requirements, returning the composition of the solutions found (to be applied to the term and environments).
solve :: forall s c m st.
  ( IsStage s
  , Ord (c s)
  , IsTerm c
  , IsTerm (Requirement c)
  , Pretty (Annotation s (Requirement c))
  , Ord (Annotation s (Requirement c))
  , Constraint s ~ c
  , m ~ StateT st Praxis
  ) => Lens' st (Constraints s) -> Disambiguating (Reducer m s) -> m (Resolver s)

solve state reduce = do
  requirements' <- Set.toList <$> use (state . requirements)
  let goals = [ Goal [(src, reason)] (foldr Assume (Branch constraint []) (Set.toList assumptions')) | (assumptions', (src, reason) :< Requirement constraint) <- requirements' ]
  solve' False (\_ -> Nothing, goals, [])
  where
    solve' :: Bool -> (Resolver s, [Goal s], [([Annotated s c], Crumbs s)]) -> m (Resolver s)
    solve' _ (_, [], failure : _) = lift $ throw $ printTrace (stageT :: StageT s) failure
    solve' _ (resolved, [], [])   = return resolved
    solve' disambiguate (resolved, goals, failures) = do
      (goals, reduction) <- reduceGoals state (reduce disambiguate) goals
      case reduction of

        TreeContradiction trace crumbs
          -> solve' False (resolved, goals, failures ++ [(trace, crumbs)])

        TreeProgress
          -> solve' False (resolved, goals, failures)

        TreeSolved (resolve, normalize) crumbs2
          -> do
            let
              resolved' :: Resolver s
              resolved' x = maybe (resolve x) (Just . sub resolve) (resolved x)

              rewrite :: forall a. (IsTerm a, IsStage s) => Annotated s a -> m (Annotated s a)
              rewrite = normalize . sub resolve

            let
              affectedByRewrite :: forall a. IsTerm a => Annotated s a -> Bool
              affectedByRewrite term = getAny (extract f term) where
                f :: forall a. IsTerm a => Annotated s a -> Any
                f x = Any (isJust (resolve x))

              rewriteGoal :: Goal s -> m (Goal s)
              rewriteGoal (Goal crumbs1 tree) =
                if any affectedByRewrite tree
                  then do
                    tree <- rewriteTree tree
                    let crumbs = crumbs1 ++ [ crumb | crumb <- crumbs2, not (crumb `elem` crumbs1) ]
                    return $ Goal crumbs tree
                  else return (Goal crumbs1 tree)

              rewriteTree :: Tree s -> m (Tree s)
              rewriteTree = \case
                Branch constraint trees -> Branch <$> recurse rewrite constraint <*> traverse rewriteTree trees
                Assume constraint tree  -> do
                  constraint <- recurse rewrite constraint
                  Assume constraint <$> saveOver (state . assumptions) (Set.insert constraint) (rewriteTree tree)

              rewriteFailure :: ([Annotated s c], Crumbs s) -> m ([Annotated s c], Crumbs s)
              rewriteFailure (trace, crumbs) = (, crumbs) <$> traverse (recurse rewrite) trace

            goals <- traverse rewriteGoal goals
            failures <- traverse rewriteFailure failures
            solve' False (resolved', goals, failures)

        TreeSkip
          | disambiguate, failure : _ <- failures -> lift $ throw $ printTrace (stageT :: StageT s) failure
          | disambiguate -> let Goal crumbs tree : _ = goals in
              lift $ throw $ "unsolved constraint: " <> pretty tree <> printCrumbs (stageT :: StageT s) crumbs
          | otherwise    -> solve' True (resolved, goals, failures)

printTrace :: (Pretty (Annotated s (Constraint s)), Pretty (Annotation s (Requirement (Constraint s)))) => StageT s -> ([Annotated s (Constraint s)], Crumbs s) -> Colored String
printTrace stage (trace, crumbs) = "unable to satisfy: "  <> pretty (last trace) <> derived <> printCrumbs stage crumbs where
  derived = case trace of
    c : _ : _ -> "\n  | derived from: " <> pretty c
    _         -> Colored.Nil

printCrumbs :: Pretty (Annotation s (Requirement (Constraint s))) => StageT s -> Crumbs s -> Colored String
printCrumbs _ [] = Colored.Nil
printCrumbs _ (crumb:crumbs) = primary <> printCrumb crumb <> (if null crumbs then Colored.Nil else secondary <> separate "\n  | - " (map printCrumb crumbs)) where
  primary = "\n  | " <> pretty (Colored.Style Colored.Bold ("primary cause: " :: Colored String))
  secondary = "\n  | " <> (if length crumbs > 1 then "secondary causes:\n  | - " else "secondary cause: ")
  printCrumb (src, reason) = pretty reason <> maybe Colored.Nil (\src -> " at " <> pretty (show src)) src


data TreeReduction m s = TreeContradiction [Annotated s (Constraint s)] (Crumbs s) | TreeProgress | TreeSolved (Solution m s) (Crumbs s) | TreeSkip

noskip :: TreeReduction m s -> TreeReduction m s
noskip TreeSkip = TreeProgress
noskip r        = r

reduceGoals :: forall s c m st.
  ( IsTerm c
  , IsStage s
  , Ord (c s)
  , Pretty (Annotation s (Requirement c))
  , Constraint s ~ c
  , m ~ StateT st Praxis
  ) => Lens' st (Constraints s) -> Reducer m s -> [Goal s] -> m ([Goal s], TreeReduction m s)

reduceGoals state reduce = \case

  [] -> return ([], TreeSkip)

  (Goal crumbs tree):goals -> do
    (tree, r1) <- reduceTree state reduce tree
    let
      goal = case tree of
        Just tree -> [Goal crumbs tree]
        Nothing   -> []
    case r1 of
      TreeContradiction trace _
        -> return (goals, TreeContradiction trace crumbs)
      TreeProgress -> do
        (goals, r2) <- reduceGoals state reduce goals
        return (goal ++ goals, noskip r2)
      TreeSolved solution _
        -> return (goal ++ goals, TreeSolved solution crumbs)
      TreeSkip ->  do
        (goals, r2) <- reduceGoals state reduce goals
        return (goal ++ goals, r2)


reduceTree :: forall s c m st.
  ( Ord (c s)
  , IsTerm c
  , IsStage s
  , Constraint s ~ c
  , m ~ StateT st Praxis
  ) => Lens' st (Constraints s) -> Reducer m s -> Tree s -> m (Maybe (Tree s), TreeReduction m s)

-- Note: The supplied assumption may only be used locally (i.e. within 'tree').
-- This means the assumption state needs to be reverted before exiting, to avoid the local assumption *or any consequents* from escaping the local context.
reduceTree state reduce tree = case tree of

  Assume constraint tree -> do
    (tree, r) <- saveOver (state . assumptions) (Set.insert constraint) $ reduceTree state reduce tree
    return (Assume constraint <$> tree, r)

  Branch constraint subtrees -> do
    assumptions' <- use (state . assumptions)
    if constraint `Set.member` assumptions'
      then return (Nothing, TreeProgress)
      else case subtrees of
        [] -> do
          -- leaf case (the constraint has not yet been reduced)
          r1 <- reduce constraint
          case r1 of
            Contradiction -> return (Just tree, TreeContradiction [constraint] [])
            Progress (Just solution) subgoals -> case subgoals of
              [] -> return (Nothing, TreeSolved solution undefined)
              _  -> return (Just (subgoalsToTree subgoals), TreeSolved solution undefined)
            Progress Nothing subgoals -> case subgoals of
              [] -> return (Nothing, TreeProgress)
              _ -> do
                (tree, r2) <- reduceTree state reduce (subgoalsToTree subgoals)
                return (tree, noskip r2)
            Skip -> return (Just tree, TreeSkip)
          where
            subgoalsToTree subgoals = Branch constraint (map subgoalToTree subgoals)
            subgoalToTree = \case
              Subgoal c     -> Branch c []
              Implies c1 c2 -> Assume c1 (Branch c2 [])
        _ -> do
          (subtrees, r1) <- foldM combine ([], TreeSkip) subtrees
          let
            r2 = case r1 of
              TreeContradiction trace crumbs -> TreeContradiction (constraint:trace) crumbs
              _                              -> r1
          let
            tree = case subtrees of
              [] -> Nothing
              _  -> Just (Branch constraint subtrees)
          return (tree, r2)
  where
    combine :: ([Tree s], TreeReduction m s) -> Tree s -> m ([Tree s], TreeReduction m s)
    combine (subtrees, r1) subtree = case r1 of
      TreeContradiction _ _ -> return (subtree : subtrees, r1)
      TreeSolved _ _        -> return (subtree : subtrees, r1)
      TreeSkip              -> reduceNext id
      TreeProgress          -> reduceNext noskip
      where
        reduceNext f = do
          (subtree', r2) <- reduceTree state reduce subtree
          let
            subtrees' = case subtree' of
              Nothing       -> subtrees
              Just subtree' -> subtree' : subtrees
          return (subtrees', f r2)
