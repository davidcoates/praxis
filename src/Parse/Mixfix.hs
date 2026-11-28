module Parse.Mixfix
  ( parse
  ) where

import           Common              hiding (asum)
import           Parse.State
import           Praxis
import           Print
import           Stage
import           Term

import           Data.Array          (bounds, elems, listArray)
import qualified Data.Array          as Array
import           Data.Foldable       (asum)
import           Data.Graph          (Graph, Vertex, reachable, vertices)
import           Data.List           (minimumBy)
import           Data.Map.Strict     (Map)
import qualified Data.Map.Strict     as Map
import           Data.Ord            (comparing)

import           Control.Applicative (Alternative (..))


-- Helper for parsing mixfix operators, respecting associativity and the precedence graph

type Toks = [Annotated Bare Tok]

data Result a = Result
  { parses  :: [(a, Toks)]
  , reached :: Toks -- ^ the input from the furthest rejected token on, or all of it if none was rejected
  }

newtype Parser a = Parser { runParser :: Toks -> Result a }

eof :: Parser ()
eof = Parser $ \ts -> case ts of
  [] -> Result [((), [])] []
  _  -> Result [] ts

match :: (Annotated Bare Tok -> Maybe a) -> Parser a
match f = Parser $ \ts -> case ts of
  (t:ts') | Just a <- f t -> Result [(a, ts')] ts
  _                       -> Result [] ts

instance Functor Parser where
  fmap f p = Parser $ \ts -> let r = runParser p ts in r { parses = [ (f x, ts') | (x, ts') <- parses r ] }

instance Applicative Parser where
  pure x = Parser $ \ts -> Result [(x, ts)] ts
  p <*> q = Parser $ \ts ->
    let
      r = runParser p ts
      rs = [ (f, runParser q ts') | (f, ts') <- parses r ]
    in
      Result [ (f x, ts'') | (f, r') <- rs, (x, ts'') <- parses r' ] (minimumBy (comparing length) (reached r : map (reached . snd) rs))

instance Alternative Parser where
  empty = Parser $ \ts -> Result [] ts
  a <|> b = Parser $ \ts -> let r = runParser a ts; r' = runParser b ts in Result (parses r ++ parses r') (minimumBy (comparing length) [reached r, reached r'])

run :: Maybe Source -> Parser (Annotated Bare Exp) -> Toks -> Praxis (Annotated Bare Exp)
run src exp ts = case runParser (exp <* eof) ts of
  Result [] (t:_)                -> throwAt (view source t) ("unexpected " <> pretty t)
  Result [] []                   -> throwAt ((\s -> s { start = end s }) <$> src) ("unexpected end of expression" :: String)
  Result [(a, [])] _             -> return a
  Result ((a, _) : (b, _) : _) _ -> throwAt src ("ambiguous expression, could be " <> pretty a <> " or " <> pretty b)

-- The transitive closure of a precedence graph
closure :: Graph -> Graph
closure g = listArray (bounds g) (map (concatMap (reachable g)) (elems g))

parse :: Maybe Source -> Toks -> Praxis (Annotated Bare Exp)
parse src ts = do
  opNodes <- use (parseState . opState . nodes)
  opDefinitions <- use (parseState . opState . definitions)
  opPrecedence <- use (parseState . opState . precedence)
  run src (mixfix opDefinitions opNodes (closure opPrecedence)) ts -- TODO skip the closure?

anyExp :: Parser (Annotated Bare Exp)
anyExp = match f where
  f (_ :< TokExp e) = Just e
  f _               = Nothing

namedOp :: Name -> Parser (Maybe Source)
namedOp n = match f where
  f ((src, _) :< TokOp m) = if m == n then Just src else Nothing
  f _                     = Nothing

mixfix :: OpDefinitions -> OpNodes -> Graph -> Parser (Annotated Bare Exp)
mixfix definitions nodes precedence = exp where

  exp :: Parser (Annotated Bare Exp)
  exp = asum (map top (vertices precedence)) <|> anyExp

  top :: Vertex -> Parser (Annotated Bare Exp)
  top n =
    (op n Closed <*> pure []) <|>
    ((\a f b -> f [a, b]) <$> higher n <*> op n (Infix Nothing) <*> higher n) <|>
    (foldRight <$> some (right n) <*> higher n) <|>
    (foldLeft <$> higher n <*> some (left n))

  foldRight :: [Annotated Bare Exp -> Annotated Bare Exp] -> Annotated Bare Exp -> Annotated Bare Exp
  foldRight [f] e    = f e
  foldRight (f:fs) e = f (foldRight fs e)

  foldLeft :: Annotated Bare Exp -> [Annotated Bare Exp -> Annotated Bare Exp] -> Annotated Bare Exp
  foldLeft e [f]    = f e
  foldLeft e (f:fs) = foldLeft (f e) fs

  right :: Vertex -> Parser (Annotated Bare Exp -> Annotated Bare Exp)
  right n =
    ((\f x -> f [x]) <$> op n Prefix) <|>
    ((\x f y -> f [x, y]) <$> higher n <*> op n (Infix (Just AssocRight)))

  left :: Vertex -> Parser (Annotated Bare Exp -> Annotated Bare Exp)
  left n =
    ((\f x -> f [x]) <$> op n Postfix) <|>
    ((\f x y -> f [y, x]) <$> op n (Infix (Just AssocLeft)) <*> higher n)

  higher :: Vertex -> Parser (Annotated Bare Exp)
  higher n = asum (map top (precedence Array.! n)) <|> anyExp

  op :: Vertex -> Fixity -> Parser ([Annotated Bare Exp] -> Annotated Bare Exp)
  op n fixity = asum [ middle op | op <- nodes !! n, fixity == snd (definitions Map.! op) ]

  middle :: Annotated Bare Op -> Parser ([Annotated Bare Exp] -> Annotated Bare Exp)
  middle op@(_ :< Op ps) = let (name, fixity) = definitions Map.! op in (<$> parts (trim fixity ps)) $ \(src, ps) -> case fixity of
    Infix _ -> \[x,y] -> build src name (x : ps ++ [y])
    Prefix  -> \[y]   -> build src name (ps ++ [y])
    Postfix -> \[x]   -> build src name (x : ps)
    Closed  -> \[]    -> build src name ps

  build :: Maybe Source -> Name -> [Annotated Bare Exp] -> Annotated Bare Exp
  build src name es = let es' = fold src es in (view source es', ()) :< Apply ((src, ()) :< Var name) es'

  fold :: Maybe Source -> [Annotated Bare Exp] -> Annotated Bare Exp
  fold src = \case
    []     -> (src, ()) :< Unit
    [e]    -> e
    (e:es) -> let es' = fold src es in (view source e <> view source es', ()) :< Pair e es'

  trim :: Fixity -> [Maybe Name] -> [Maybe Name]
  trim = \case
    Infix _ -> tail . init
    Prefix  -> init
    Postfix -> tail
    Closed  -> id

  parts :: [Maybe Name] -> Parser (Maybe Source, [Annotated Bare Exp])
  parts = \case
    []             -> pure (Nothing, [])
    (Just n : ps)  -> (\s1 (s2, es) -> (s1 <> s2, es)) <$> namedOp n <*> parts ps
    (Nothing : ps) -> (\e (s, es) -> (s, e:es)) <$> anyExp <*> parts ps
