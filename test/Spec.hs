{-# LANGUAGE OverloadedStrings #-}

-- | Regression tests for the verification condition generators.
--
-- These call out to an SMT solver, so a @z3@ executable must be on the @PATH@.
module Main (main) where

import           Control.Exception                (SomeException, displayException,
                                                   evaluate, try)
import           Control.Monad                    (unless)
import           Control.Monad.Writer             (execWriterT)
import           Data.SBV                         (AlgReal, isTheorem)
import           System.Exit                      (exitFailure)
import           System.IO                        (BufferMode (..), hSetBuffering,
                                                   stdout)

import           Language.Expression.Example      (examplePredicate)
import           Language.Expression.Prop
import           Language.Verification
import           Language.Verification.Conditions (multiIfVCs)
import           Language.While.Hoare
import           Language.While.Hoare.Prover
import           Language.While.Syntax
import           Language.While.Syntax.Sugar
import qualified Language.While.Test              as While

type Cond = WhileProp String Bool
type Cmd = AnnCommand String ()
type Result = Either (VerifierError (WhileVar String)) Bool

--------------------------------------------------------------------------------
--  Test cases
--------------------------------------------------------------------------------

data Test = Test String (IO (Maybe String))
-- ^ A name, and an action returning a description of the failure, if any.

tests :: [Test]
tests =
  [ Test "Language.While.Test.test" $ expectResult True While.test
  , Test "examplePredicate is a theorem" $ do
      ok <- isTheorem examplePredicate
      return $ if ok then Nothing else Just "not a theorem"

  , proves "{T} x:=5 {x=5}" true (setX 5) xIs5
  , refutes "{T} x:=1 {x=5}" true (setX 1) xIs5

  -- If commands without an else: when no branch is taken, the precondition has
  -- to imply the postcondition.
  , multiIf "{T} (no branches) {x=5}" False
      true []
  , multiIf "{x=5} (no branches) {x=5}" True
      xIs5 []
  , multiIf "{T} if y<0 then x:=5 {x=5}" False
      true [(Just yNeg, setX 5)]
  , multiIf "{T} if y<0 then x:=5 else if y>0 then x:=5 {x=5}" False
      true [(Just yNeg, setX 5), (Just ("y" .> 0), setX 5)]
  , multiIf "{x=5} if y<0 then x:=5 {x=5}" True
      xIs5 [(Just yNeg, setX 5)]
  , multiIf "{T} if y<0 then x:=5 else if y>=0 then x:=5 {x=5}" True
      true [(Just yNeg, setX 5), (Just ("y" .>= 0), setX 5)]
  , multiIf "{T} if y<0 then x:=5 else x:=5 {x=5}" True
      true [(Just yNeg, setX 5), (Nothing, setX 5)]
  , multiIf "{T} if y<0 then x:=5 else x:=1 {x=5}" False
      true [(Just yNeg, setX 5), (Nothing, setX 1)]

  -- An annotation at the head of a command has to follow from the precondition.
  , refutes "{T} {F} x:=1 {x=5}" true (false ^^^ setX 1) xIs5
  , refutes "{T} {x=4} x:=x+1 {x=5}" true (xIs4 ^^^ incX) xIs5
  , refutes "{T} if y<0 then {F} x:=1 else {F} x:=2 {x=5}" true
      (CIf yNeg (false ^^^ setX 1) (false ^^^ setX 2)) xIs5
  , refutes "{T} ({F} x:=1); y:=0 {x=5}" true
      ((false ^^^ setX 1) \\ "y" .=. 0) xIs5
  , proves "{x=4} {x=4} x:=x+1 {x=5}" xIs4 (xIs4 ^^^ incX) xIs5
  , proves "{x=4 & y=0} {x=4} x:=x+1 {x=5 & y=0}"
      (xIs4 *&& expr ("y" .== 0)) (xIs4 ^^^ incX) (xIs5 *&& expr ("y" .== 0))

  -- Annotations between sequenced commands, and loop invariants.
  , refutes "{T} y:=0; {F} x:=1 {x=5}" true
      ("y" .=. 0 \\ false ^^^ setX 1) xIs5
  , refutes "{T} {y>=0} while y>0 do {y>=0} y:=0 {T}" true (yNonNeg ^^^ loop) true
  , refutes "{T} while y>0 do {y>=0} y:=0 {T}" true loop true
  , refutes "{y>=0} while y>0 do {y>=0} y:=-1 {T}" yNonNeg
      (CWhile ("y" .> 0) (yNonNeg ^^^ ("y" .=. (0 - 1)))) true
  , proves "{y>=0} while y>0 do {y>=0} y:=0 {y=0}" yNonNeg loop (expr ("y" .== 0))

  -- Sequencing is associative, so the bracketing must not matter.
  , proves "{T} (y:=3; {y>=0} while ...); x:=5 {x=5}" true
      (("y" .=. 3 \\ yNonNeg ^^^ loop) \\ setX 5) xIs5
  , proves "{T} y:=3; ({y>=0} while ...; x:=5) {x=5}" true
      ("y" .=. 3 \\ yNonNeg ^^^ loop \\ setX 5) xIs5
  , proves "{T} z:=1; (y:=3; ({y>=0} while ...; x:=5)) {x=5}" true
      ("z" .=. 1 \\ "y" .=. 3 \\ yNonNeg ^^^ loop \\ setX 5) xIs5
  , proves "{T} y:=3; (({y>=0} while ...; z:=1); x:=5) {x=5}" true
      ("y" .=. 3 \\ (yNonNeg ^^^ loop \\ "z" .=. 1) \\ setX 5) xIs5
  , proves "{T} y:=3; {y>=0} (while ...; x:=5) {x=5}" true
      ("y" .=. 3 \\ (yNonNeg ^^^ (loop \\ setX 5))) xIs5
  , proves "{T} y:=3; ({y>=0} while ...; ({y>=0} while ...; x:=5)) {x=5}" true
      ("y" .=. 3 \\ yNonNeg ^^^ loop \\ yNonNeg ^^^ loop \\ setX 5) xIs5
  , refutes "{T} y:=-3; ({y>=0} while ...; x:=5) {x=5}" true
      ("y" .=. (0 - 3) \\ yNonNeg ^^^ loop \\ setX 5) xIs5
  , refutes "{T} y:=3; ({y>=0} while ...; x:=1) {x=5}" true
      ("y" .=. 3 \\ yNonNeg ^^^ loop \\ setX 1) xIs5

  -- Missing annotations are reported as an error value, not an exception.
  , unannotated "{T} while y>0 do y:=0 {T}" (CWhile ("y" .> 0) ("y" .=. 0))
  , unannotated "{T} y:=3; while y>0 do {y>=0} y:=0 {T}" ("y" .=. 3 \\ loop)
  , unannotated "{T} y:=3; (while y>0 do {y>=0} y:=0; x:=5) {T}"
      ("y" .=. 3 \\ loop \\ setX 5)
  ]

true, false, xIs4, xIs5, yNonNeg :: Cond
true = plit True
false = plit False
xIs4 = expr ("x" .== 4)
xIs5 = expr ("x" .== 5)
yNonNeg = expr ("y" .>= 0)

yNeg :: WhileExpr String Bool
yNeg = "y" .< 0

-- | @x := e@
setX :: WhileExpr String AlgReal -> Cmd
setX e = "x" .=. e

incX, loop :: Cmd
incX = "x" .=. "x" + 1
loop = CWhile ("y" .> 0) (yNonNeg ^^^ ("y" .=. 0))

--------------------------------------------------------------------------------
--  Building tests
--------------------------------------------------------------------------------

proves, refutes :: String -> Cond -> Cmd -> Cond -> Test
proves = triple True
refutes = triple False

triple :: Bool -> String -> Cond -> Cmd -> Cond -> Test
triple expected name precond cmd postcond =
  Test name . expectResult expected $ provePartialHoare precond postcond cmd

-- | The while language only has two-branch ifs, so check the conditions
-- 'multiIfVCs' generates directly. The postcondition is always @x=5@.
multiIf :: String -> Bool -> Cond -> [(Maybe (WhileExpr String Bool), Cmd)] -> Test
multiIf name expected precond branches = Test ("multiIfVCs: " ++ name) $
  case execWriterT (multiIfVCs generateVCs' expr (precond, xIs5, branches)) of
    Nothing  -> return (Just "no verification conditions generated")
    Just vcs -> expectResult expected . runVerifier $
      query (evalPropSimple (propAnd vcs)) ()

unannotated :: String -> Cmd -> Test
unannotated name cmd = Test ("not sufficiently annotated: " ++ name) $ do
  result <- provePartialHoare true true cmd
  return $ case result of
    Left VEInsufficientAnnotations -> Nothing
    _ -> Just ("expected VEInsufficientAnnotations, got " ++ showResult result)

expectResult :: Bool -> IO Result -> IO (Maybe String)
expectResult expected action = do
  result <- action
  return $ case result of
    Right b | b == expected -> Nothing
    _ -> Just ("expected Right " ++ show expected ++ ", got " ++ showResult result)

showResult :: Result -> String
showResult = either (("Left: " ++) . displayException) (("Right " ++) . show)

--------------------------------------------------------------------------------
--  Running tests
--------------------------------------------------------------------------------

runTest :: Test -> IO Bool
runTest (Test name action) = do
  outcome <- try (action >>= evaluate)
  let failure = case outcome of
        Left e  -> Just ("exception: " ++ displayException (e :: SomeException))
        Right r -> r
  case failure of
    Nothing  -> putStrLn ("ok    " ++ name)
    Just msg -> putStrLn ("FAIL  " ++ name ++ "\n        " ++ msg)
  return (failure == Nothing)

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  results <- mapM runTest tests
  let failed = length (filter not results)
  putStrLn (show (length results) ++ " tests, " ++ show failed ++ " failed")
  unless (failed == 0) exitFailure
