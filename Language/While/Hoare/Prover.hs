{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE LambdaCase       #-}
{-# LANGUAGE TypeFamilies     #-}

module Language.While.Hoare.Prover where

import           Data.SBV                (SBV)

import           Language.Expression.Prop
import           Language.Verification
import           Language.Verification.Core (throwQuery)

import           Language.While.Hoare
import           Language.While.Syntax


-- | Check that the given Hoare partial correctness triple holds. If the command
-- is not sufficiently annotated, running the query results in
-- 'VEInsufficientAnnotations'.
checkPartialHoare
  :: (VerifiableVar (WhileVar l), VarSym (WhileVar l) ~ SBV)
  => WhileProp l Bool
  -> WhileProp l Bool
  -> AnnCommand l a
  -> Query (WhileVar l) (SBV Bool)
checkPartialHoare precond postcond cmd =
  do vcs <- case generateVCs precond postcond cmd of
              Just x  -> return x
              Nothing -> throwQuery VEInsufficientAnnotations

     let bigVC = foldr (*&&) (plit True) vcs

     evalPropSimple bigVC

provePartialHoare
  :: (VerifiableVar (WhileVar l), VarSym (WhileVar l) ~ SBV, VarEnv (WhileVar l) ~ ())
  => WhileProp l Bool
  -> WhileProp l Bool
  -> AnnCommand l a
  -> IO (Either (VerifierError (WhileVar l)) Bool)
provePartialHoare precond postcond cmd =
  runVerifier . flip query () $ checkPartialHoare precond postcond cmd
