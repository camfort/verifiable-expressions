## 0.7.0 (26 Dec 2026)
Programs that used to verify may now, correctly, fail to verify.

* Soundness: `multiIfVCs` checks that the postcondition holds when no branch is
  taken and there is no else branch. **Breaking:** it now needs a `MonadWriter`
  instance to emit that condition, like the other generators, instead of `Monad`.
* Soundness: `generateVCs` checks that an annotation at the head of a command
  follows from the precondition, instead of assuming it.
* `generateVCs` accepts annotated commands inside sequences nested to the right,
  as in `a \\ (inv ^^^ while) \\ b`.
* **Breaking:** `provePartialHoare` and `checkPartialHoare` report insufficiently
  annotated commands as the new `VerifierError` constructor
  `VEInsufficientAnnotations`, instead of throwing an `IOException`.
* Export `throwQuery` from `Language.Verification`.
* Add a test suite. It needs a `z3` executable.

## 0.6.4 (26 Dec 2026)
* Support SBV 11 to 14, which need GHC 9.8 or later (#9)
* Cabal builds under GHC 9.14, which needs SBV 14.9
* Allow containers 0.7 and 0.8

## 0.6.3 (23 Sep 2025)
* Stack builds using LTS-24.2
* Cabal builds under GHC 9.0 thru 9.12

## 0.6.2 (16 Jun 2021)
* Support GHC 9.0

## 0.6.1 (03 Mar 2021)
* Require at least Vinyl 0.9 (`RMap` etc. via type classes)
* Support at least GHC 8.6, 8.8, 8.10
