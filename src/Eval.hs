module Eval
  ( run
  , runMain

  , Evaluation(..)
  ) where

import           Common
import qualified Data.Map.Strict    as Map
import           Eval.State
import           Eval.Value         (Value, integerToValue, valueToInteger)
import qualified Eval.Value         as Value
import           Introspect
import           Lower.Monomorphize (specializedCon)
import           Praxis
import           Term


import           Control.Monad      (replicateM)
import           Control.Monad.Fix  (mfix)
import           Data.Char          (isAscii, isDigit, isSpace)
import           Data.List          (dropWhileEnd)
import           Data.Maybe         (mapMaybe)
import           System.IO          (isEOF)


type family Evaluation a where
  Evaluation Exp = Value
  Evaluation _   = ()

run :: IsTerm a => Typed a -> Praxis (Evaluation a)
run term = context .= "evaluate" >> eval term

runMain :: Praxis ()
runMain = do
  context .= "evaluate"
  entry <- use mainName
  case entry of
    Nothing     -> throw ("missing main function" :: String)
    Just rename -> do
      Just (Value.Fn f) <- (evalState . valueEnv) `uses` Map.lookup rename
      f Value.Unit
      return ()

eval :: IsTerm a => Typed a -> Praxis (Evaluation a)
eval term = ($ term) $ case typeof (view value term) of
  ProgramT -> evalProgram
  ExpT     -> evalExp
  _        -> error "Eval.eval: unexpected term type"

evalProgram :: Typed Program -> Praxis ()
evalProgram (_ :< Program decls) = traverse evalDecl decls >> return ()

-- | A helper for decls, irrefutably matching the [b] argument
irrefMapM :: Monad m => ((a, b) -> m c) -> [a] -> [b] -> m [c]
irrefMapM f as bs = case as of
  []     -> return []
  (a:as) -> case bs of
    ~(b:bs) -> do
      c <- f (a, b)
      cs <- irrefMapM f as bs
      return (c : cs)

evalDecl :: Typed Decl -> Praxis ()
evalDecl (_ :< decl) = case decl of

  DeclRec decls -> do
    let
      declTerms = mapMaybe (\(_ :< decl) -> case decl of { DeclRecTerm declTerm -> Just declTerm; _ -> Nothing }) decls
      (names, exps) = unzip [ (name, exp) | (_ :< DeclTermVar name _ exp) <- declTerms ]
    -- To support mutual recursion, each function needs to see the evaluation of all other functions (including itself).
    -- Leverage mfix to find the fixpoint.
    mfix $ \values -> do
      -- Evaluate each of the functions in turn, with all of the evaluations in the environment
      -- Note: The use of irrefMapM here is essential to avoid divergence of mfix.
      irrefMapM (\(name, value) -> (evalState . valueEnv) %= Map.insert name value) names values
      traverse evalExp exps
    return ()

  DeclSugar _ -> error "sugar survived desugaring"

  DeclSyn _ _ -> error "synonym survived kind checking"

  DeclTerm decl -> evalDeclTerm decl

  DeclType _ -> return ()


evalDeclTerm :: Typed DeclTerm -> Praxis ()
evalDeclTerm (_ :< decl) = case decl of

  DeclTermVar name _ exp -> do
    value <- evalExp exp
    (evalState . valueEnv) %= Map.insert name value

  DeclTermSugar _ -> error "sugar survived desugaring"


lookupValue :: Maybe Source -> Name -> Praxis Value
lookupValue src name = do
  entry <- (evalState . valueEnv) `uses` Map.lookup name
  case entry of
     Just val -> return val
     Nothing  -> throwAt src ("unknown variable " <> pretty name)

evalExp :: Typed Exp -> Praxis Value
evalExp ((src, ty) :< exp) = case exp of

  Apply f x -> do
    Value.Fn f <- evalExp f
    x <- evalExp x
    f x

  -- A closure is the partial application of a (top-level) function to the tuple of captured values.
  Closure captures name -> do
    values <- traverse (lookupValue src . fst) captures
    Value.Fn fn <- lookupValue src name
    return (Value.Fn (\val -> fn (Value.Pair (foldr1 Value.Pair values) val)))

  Case exp alts -> do
    val <- evalExp exp
    evalCase src val alts

  Con name -> do
    case ty of
      (_ :< TypeFn _ _) -> return $ Value.Fn (\val -> return $ Value.Data name (Just val))
      _                 -> return $ Value.Data name Nothing

  Defer exp1 exp2 -> do
    val <- evalExp exp1
    evalExp exp2
    return val

  If condExp thenExp elseExp -> do
    Value.Bool cond <- evalExp condExp
    if cond then evalExp thenExp else evalExp elseExp

  Inbuilt inbuilt tys -> evalInbuilt inbuilt tys

  Lambda pat exp -> return $ Value.Fn $ \val -> save (evalState . valueEnv) $ forceMatch src val pat >> evalExp exp

  Let bind exp -> save (evalState . valueEnv) $ do
    evalBind bind
    evalExp exp

  Lit lit -> pure $ case lit of
    Bool    val -> Value.Bool val
    Char    val -> Value.Char val
    Integer val -> let (_ :< TypeCon n) = ty in integerToValue n val
    String  val -> Value.String val

  Read _ exp -> evalExp exp

  Pair exp1 exp2 -> Value.Pair <$> evalExp exp1 <*> evalExp exp2

  Seq exp1 exp2 -> do
    evalExp exp1
    val <- evalExp exp2
    return val

  Sig exp _ -> evalExp exp


  SpecializeCon _ _ -> error "specialization survived lowering"

  SpecializeVar _ _ -> error "specialization survived lowering"

  Sugar _ -> error "sugar survived desugaring"

  Switch alts -> evalSwitch src alts

  Term.Unit -> return Value.Unit

  Var var -> lookupValue src var

  Where exp decls -> save (evalState . valueEnv) $ do
    traverse evalDeclTerm decls
    evalExp exp


evalInbuilt :: Inbuilt -> [Typed Type] -> Praxis Value
evalInbuilt inbuilt tys = return $ case inbuilt of
  InbuiltAdd      -> liftIII (+)
  InbuiltSubtract -> liftIII (-)
  InbuiltMultiply -> liftIII (*)
  InbuiltNegate   -> liftI $ \(con, decon) -> Value.Fn (\x -> return (con (negate (decon x))))
  InbuiltGetInt   -> liftI $ \(con, decon) -> Value.Fn (\Value.Unit -> getInt con decon)
  InbuiltPutInt   -> liftI $ \(_, decon)   -> Value.Fn (\i -> liftIOUnsafe (print (decon i) >> pure Value.Unit))
  InbuiltEq       -> liftIIB (==)
  InbuiltNeq      -> liftIIB (/=)
  InbuiltLt       -> liftIIB (<)
  InbuiltGt       -> liftIIB (>)
  InbuiltLte      -> liftIIB (<=)
  InbuiltGte      -> liftIIB (>=)
  InbuiltGetStr   -> Value.Fn (\Value.Unit -> Value.String <$> liftIOUnsafe getStr)
  InbuiltGetLine  -> Value.Fn (\Value.Unit -> readLine)
  InbuiltPutStr   -> Value.Fn (\(Value.String s) -> liftIOUnsafe (putStr s) >> pure Value.Unit)
  InbuiltPutStrLn -> Value.Fn (\(Value.String s) -> liftIOUnsafe (putStrLn s) >> pure Value.Unit)
  InbuiltCompose  -> Value.Fn (\(Value.Pair (Value.Fn f) (Value.Fn g)) -> pure (Value.Fn (\x -> g x >>= f)))
  InbuiltPrint    -> Value.Fn (\x -> liftIOUnsafe (print x) >> pure Value.Unit)
  InbuiltNewArray -> Value.Fn $ \(Value.Pair (Value.USize n) (Value.Fn f)) -> do
    when (toInteger n > toInteger (maxBound :: Int)) $ throw ("array too large" :: String)
    replicateM (fromIntegral n) (f Value.Unit) >>= Value.newArray
  InbuiltAtArray  -> Value.Fn (\(Value.Pair (Value.Array a) (Value.USize i)) -> Value.readArray a i)
  InbuiltLenArray -> Value.Fn (\(Value.Array a) -> Value.USize <$> Value.lenArray a)
  InbuiltSetArray -> Value.Fn (\(Value.Pair (Value.Array a) (Value.Pair (Value.USize i) e)) -> Value.writeArray a i e >> pure (Value.Array a))
  InbuiltCopy     -> Value.Fn pure -- values are immutable, so a copy is the value itself
  InbuiltDrop     -> Value.Fn (\_ -> pure Value.Unit) -- memory is managed by the Haskell runtime
  InbuiltNot      -> Value.Fn (\(Value.Bool a) -> pure (Value.Bool (not a)))
  InbuiltOr       -> Value.Fn (\(Value.Pair (Value.Bool a) (Value.Bool b)) -> pure (Value.Bool (a || b)))
  InbuiltAnd      -> Value.Fn (\(Value.Pair (Value.Bool a) (Value.Bool b)) -> pure (Value.Bool (a && b)))
  where
    con = let [_ :< TypeCon n] = tys in integerToValue n
    decon = valueToInteger
    liftI f = f (con, decon)
    liftIII f = Value.Fn (\(Value.Pair x y) -> return (con (f (decon x) (decon y))))
    liftIIB f = Value.Fn (\(Value.Pair x y) -> return (Value.Bool (f (decon x) (decon y))))

-- | Read the rest of the input.
getStr :: IO String
getStr = do
  eof <- isEOF
  if eof then return "" else (:) <$> getChar <*> getStr

-- | Read a line without its newline, or None at the end of the input.
readLine :: Praxis Value
readLine = do
  eof <- liftIOUnsafe isEOF
  if eof
    then (\none -> Value.Data none Nothing) <$> specializedCon (mkName "None") [string]
    else do
      line <- liftIOUnsafe getLine
      (\some -> Value.Data some (Just (Value.String line))) <$> specializedCon (mkName "Some") [string]
  where
    string = unsourced (TypeCon (mkName "String"))

-- | Read a line holding a decimal integer, which must be within the bounds of the type.
getInt :: (Integer -> Value) -> (Value -> Integer) -> Praxis Value
getInt con decon = do
  eof <- liftIOUnsafe isEOF
  line <- if eof then throw failed else liftIOUnsafe getLine
  n <- maybe (throw failed) return (parseInteger line)
  let v = con n
  if decon v == n then return v else throw ("integer out of range" :: String)
  where
    failed = "failed to read an integer" :: String
    parseInteger s = case dropWhileEnd space (dropWhile space s) of
      '-' : ds -> negate <$> digits ds
      '+' : ds -> digits ds
      ds       -> digits ds
    digits ds = if not (null ds) && all isDigit ds then Just (read ds) else Nothing
    -- The whitespace of C's isspace
    space c = isAscii c && isSpace c

evalSwitch :: Maybe Source -> [(Typed Exp, Typed Exp)] -> Praxis Value
evalSwitch src [] = throwAt src ("inexhaustive switch" :: String)
evalSwitch src ((condExp,bodyExp):alts) = do
  Value.Bool cond <- evalExp condExp
  if cond then evalExp bodyExp else evalSwitch src alts

evalCase :: Maybe Source -> Value -> [(Typed Pat, Typed Exp)] -> Praxis Value
evalCase src val [] = throwAt src ("no matching pattern for value " <> pretty (show val))
evalCase src val ((pat,exp):alts) = case tryMatch val pat of
  Just doMatch -> save (evalState . valueEnv) $ do
    doMatch
    evalExp exp
  Nothing ->
    evalCase src val alts

forceMatch :: Maybe Source -> Value -> Typed Pat -> Praxis ()
forceMatch src val pat = case tryMatch val pat of
  Just doMatch -> doMatch
  Nothing -> throwAt src ("no matching pattern for value " <> pretty (show val))

evalBind :: Typed Bind -> Praxis ()
evalBind ((src, _) :< Bind pat exp) = do
  exp <- evalExp exp
  forceMatch src exp pat

tryMatch :: Value -> Typed Pat -> Maybe (Praxis ())
tryMatch val ((_, t) :< pat) = case pat of

  PatAt name pat
    -> (\doMatch -> do { evalState . valueEnv %= Map.insert name val; doMatch }) <$> tryMatch val pat

  PatData name pat | Value.Data name' val <- val
    -> if name /= name' then Nothing else case (pat, val) of
      (Just pat, Just val) -> tryMatch val pat
      _                    -> Just (return ())

  PatHole
    -> Just (return ())

  PatLit pat -> if match then Just (return ()) else Nothing where
    match = case (pat, val) of
      (Bool x, Value.Bool y) -> x == y
      (Char x, Value.Char y) -> x == y
      (Integer x, y)         -> x == valueToInteger y
      _                      -> False

  PatPair pat1 pat2 | Value.Pair val1 val2 <- val
    -> liftA2 (>>) (tryMatch val1 pat1) (tryMatch val2 pat2)

  PatUnit
    -> Just (return ())

  PatVar name
    -> Just $ evalState . valueEnv %= Map.insert name val

  _
    -> Nothing
