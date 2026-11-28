module Print
  ( unlabelled
  ) where

import           Common
import           Data.Foldable        (toList)
import qualified Data.Monoid.Colorful as Colored
import           Introspect
import           Stage
import           Syntax.Prism
import qualified Syntax.Syntax        as Syntax
import           Syntax.Syntax        (Syntax, SyntaxT)
import           Syntax.Term
import           Term
import           Token


newtype Printer a = Printer { runPrinter :: a -> Maybe [Token] }

force :: Printer a -> a -> [Token]
force (Printer f) x = case f x of
  Nothing -> []
  Just xs -> xs

instance Syntax Printer where
  f <$> g = Printer $ \x -> case destruct f x of
    Nothing -> Nothing
    Just y  -> Just (force g y)
  f <*> g = Printer $ \(a, b) -> Just (force f a ++ force g b)
  empty = Printer $ const Nothing
  Printer f <|> Printer g = Printer $ \x -> case f x of
    Nothing -> g x
    Just xs -> Just xs
  pure = const Syntax.empty
  match _ f = Printer $ \x -> Just [f x]
  expected err = Printer (error err)
  direction _ = Syntax.DirectionPrint

instance IsStage s => SyntaxT Printer s where
  annotated (Printer f) = Printer $ \x -> case f (view value x) of
    Nothing -> Nothing
    Just xs -> Just (Annotation (label x) : xs)
  blank _ _ = Syntax.empty

indent :: Int -> String
indent n = replicate (2*n) ' '

layout :: [Token] -> Colored String
layout ts = layout' (-1) Colored.Nil ts where

  layout' :: Int -> Colored String -> [Token] -> Colored String
  layout' depth prefix ts = case ts of

    Layout t : ts ->
      let
        depth' = case t of { '{' -> depth + 1 ; ';' -> depth ; '}' -> depth - 1 ; c -> error ("layout: unexpected layout token " ++ [c]) }
      in
        -- Note: Here we suppress newline for the top-level block start (the first token for programs)
        layout' depth' ((if depth == (-1) then "" else "\n") <> Colored.Value (indent depth')) ts

    t : ts ->
      let
        cs = pretty t
      in
        if null cs
          then layout' depth prefix ts
          else prefix <> cs <> layout' depth (Colored.Value " ") ts

    [] -> Colored.Nil


instance (IsTerm a, IsStage s, x ~ Annotation s a) => Pretty (Tag (Maybe Source, x) (a s)) where
  pretty x = layout (force (Syntax.annotated (syntax (termT :: TermT a))) x)

unlabelled :: forall a s. (IsTerm a, IsStage s) => Annotated s a -> Colored String
unlabelled x = layout (filter (not . isLabel) (force (Syntax.annotated (syntax (termT :: TermT a))) x)) where
  isLabel = \case
    Annotation _ -> True
    _            -> False

-- Do not show the label for compositional structures where the label of the parent is obvious from the label of the children.
-- I.e. ([a] a, ([b] b, [c] c)) instead of [(a, b, c)] ([a] a, [(b, c)] ([b] b, [c] c))
hideLabel :: IsTerm a => a s -> Bool
hideLabel x = case typeof x of
  ExpT -> case x of
    Pair _ _    -> True
    Apply _ _   -> True
    Closure _ _ -> True
    Lambda _ _  -> True
    Read _ _    -> True
    Sig _ _     -> True
    _           -> False
  PatT -> case x of
    PatPair _ _ -> True -- Note: Not trivial due to references/views: e.g. [?v (a, b)] (a, b) ~ ([?v a] a, ([?v b] b), but still simple enough to ignore.
    _           -> False
  TypeT -> case x of
    TypeApply _ _   -> True
    TypeApplyOp _ _ -> True
    _               -> False
  _ -> False

label :: forall a s. (IsTerm a, IsStage s) => Annotated s a -> Colored String
label ((s, a) :< x)
  | hideLabel x = Colored.Nil
  | otherwise = let stage = (stageT :: StageT s) in case termT :: TermT a of
    ExpT
      | TypedT <- stage -> pretty a
    DataConT
      | TypedT <- stage -> pretty a
    KindRequirementT
      | KindedT <- stage -> pretty a
    PatT
      | TypedT <- stage -> pretty a
    TypeT
      | KindedT <- stage -> pretty a
    TypePatT
      | KindedT <- stage -> pretty a
    TypeRequirementT
      | TypedT <- stage -> pretty a
    _ -> Colored.Nil

instance Pretty TypeReason where
  pretty = \case
    TypeReasonApply e -> "application " <> written e
    TypeReasonBind b -> "binding " <> written b
    TypeReasonCaptured n -> "variable " <> pretty n <> " captured"
    TypeReasonCaseCongruence -> "case(s) expression branches must have the same type"
    TypeReasonConstructor n  -> "constructor " <> pretty n
    TypeReasonFunctionCongruence n sig -> case sig of
      Nothing  -> "function " <> pretty n
      Just sig -> "function " <> pretty n <> " with signature " <> written sig
    TypeReasonHole -> "discarded by hole pattern"
    TypeReasonIfCondition  -> "if expression condition must have type Bool"
    TypeReasonIfCongruence -> "if expression branches must have the same type"
    TypeReasonIntegerLiteral i -> "integer literal " <> pretty (show i)
    TypeReasonRead n -> "read of " <> pretty n
    TypeReasonSignature t -> "signature " <> written t
    TypeReasonSpecialization n -> "specialization of " <> pretty n
    TypeReasonSwitchCondition -> "switch expression condition must have type Bool"
    TypeReasonSwitchCongruence -> "switch expression branches must have the same type"
    TypeReasonMultiAlias n -> "variable " <> pretty n <> " is not a unique alias"
    TypeReasonMultiUse n -> "variable " <> pretty n <> " used more than once"
    TypeReasonNotConsumed n -> "variable " <> pretty n <> " is not consumed"
    TypeReasonNotConsumedInBranch n -> "variable " <> pretty n <> " is not consumed in every branch"

instance Pretty KindReason where
  pretty = \case
    KindReasonTypeApply t -> "type application " <> written t
    KindReasonTypeApplyOp t -> "type operator application " <> written t
    KindReasonDataCon c -> "data constructor " <> written c
    KindReasonData n args -> "data type " <> pretty n <> (case args of { [] -> ""; _ -> " with argument(s) " <> separate ", " (map written args) })
    KindReasonType t -> "type " <> written t
    KindReasonTypePat t -> "type pattern " <> written t
    KindReasonQType t -> "qualified type " <> written t
