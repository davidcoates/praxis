module Main where

import qualified Codegen
import           Common
import           Eval               (runMain)
import           Inbuilts           (runWithPrelude)
import           Introspect
import           Praxis
import           Util               (eval, lower)

import           System.Environment
import           System.Exit        (exitFailure)
import           System.FilePath    (dropExtension, hasExtension)
import           System.IO


main :: IO ()
main = hSetBuffering stdin LineBuffering >> do
  args <- getArgs
  result <- runWithPrelude (parse args)
  case result of
    Left err -> hFlush stdout >> hPutStrLn stderr err >> exitFailure
    Right () -> return ()

data Mode = Interactive (Maybe FilePath)
          | Interpret FilePath
          | Compile FilePath FilePath Bool
          -- ^ Input, output, and whether to stop after writing the LLVM IR

parseFilename :: [String] -> ([String], Maybe FilePath)
parseFilename args = case args of
  (('-':_):_) -> (args, Nothing)
  (file:args) -> (args, Just file)
  _           -> (args, Nothing)

parseOutput :: [String] -> Praxis ([String], Maybe FilePath)
parseOutput args = case break (== "-o") args of
  (before, "-o" : out : after) -> return (before ++ after, Just out)
  (_, ["-o"])                  -> throw ("missing argument to -o" :: String)
  _                            -> return (args, Nothing)

parseOpts :: [String] -> Praxis Mode
parseOpts args = do
  context .= "initial"
  let has flag = flag `elem` args
      rest = filter (`notElem` ["-h", "-d", "-i", "-c", "--emit-llvm"]) args
  when (has "-h") help
  when (has "-d") (flags . debug .= True)
  (rest, output) <- parseOutput rest
  (rest, file) <- pure (parseFilename rest)
  when (not (null rest)) $ throw (pretty "unknown option: " <> pretty (unwords rest))
  if has "-i"
    then return (Interactive file)
    else case file of
      Just file
        | has "-c" || has "--emit-llvm" -> do
            let out = case output of
                  Just out -> out
                  Nothing  -> if hasExtension file then dropExtension file else file ++ ".out"
            return (Compile file out (has "--emit-llvm"))
        | otherwise -> return (Interpret file)
      Nothing -> throw (pretty "missing file")

parse :: [String] -> Praxis ()
parse xs = do
  mode <- parseOpts xs
  case mode of
    Interactive file -> do
      case file of
        Just file -> do
          text <- liftIO (readFile file)
          eval ProgramT file text
          repl
        Nothing   -> repl
    Interpret file -> do
      text <- liftIO (readFile file)
      eval ProgramT file text
      runMain
    Compile file out emitLLVM -> do
      text <- liftIO (readFile file)
      program <- lower ProgramT file text
      m <- Codegen.run program
      Codegen.compile m out emitLLVM

help :: Praxis a
help = Praxis.abort (pretty helpStr) where
  helpStr = "usage: praxis [infile] [OPTION]...\n\n" ++ unlines helpOpts
  helpOpts =
    [ "-c           compile to an executable (with clang)"
    , "--emit-llvm  write the LLVM IR only"
    , "-o <file>    the output of -c (default: the input without its extension)"
    , "-d           debug"
    , "-i           interactive"
    , "-h           help"
    ]

repl :: Praxis ()
repl = do
  liftIO (putStr "> " >> hFlush stdout)
  eof <- liftIO isEOF
  if eof then liftIO (putStrLn "") else do
    result <- try (liftIO getLine >>= evalAndPrint)
    case result of
      Left err -> liftIO (hFlush stdout >> hPutStrLn stderr err)
      Right _  -> return ()
    repl

evalAndPrint :: String -> Praxis ()
evalAndPrint s = do
  -- TODO fix this so we can have declarations
  v <- eval ExpT "<interactive>" s
  liftIO $ print v
