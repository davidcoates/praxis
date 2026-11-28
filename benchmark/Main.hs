{-# LANGUAGE QuasiQuotes #-}

module Main where

import           Introspect
import           Util

import           Criterion
import           Criterion.Main    (defaultMain)
import           Text.RawString.QQ


program1 = trim [r|
rec datatype List a = Nil | Cons (a, List a)

rec
  map : forall ?v a b. (?v a -> b) -> ?v List a -> List b
  map f = cases
    Nil          -> Nil
    Cons (x, xs) -> Cons (f x, map f xs)

rec
  sum : forall &r. &r List I32 -> I32
  sum = cases
    Nil          -> 0
    Cons (x, xs) -> x + sum xs
|]

main :: IO  ()
main = defaultMain
  [
    bgroup "program1" [
      bench "parse" $ nfIO (runPretty (parse ProgramT "<program>" program1)),
      bench "check" $ nfIO (runPretty (check ProgramT "<program>" program1)),
      bench "lower" $ nfIO (runPretty (lower ProgramT "<program>" program1))
    ]
  ]
