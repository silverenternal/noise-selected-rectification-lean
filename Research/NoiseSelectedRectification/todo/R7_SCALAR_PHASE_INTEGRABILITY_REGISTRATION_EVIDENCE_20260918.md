# R7 scalar phase/integrability registration (2026-09-18)

Seven scalar modules independently compile without `sorryAx` and are now
registered:

* `R7LogTailScalarIntegrableMovingPhase.lean` proves dominated moving-phase
  convergence and set-integral convergence;
* `R7LogTailScalarIntegrableRegime.lean` supplies integrability and dominated
  convergence for the critical weight;
* `R7LogTailScalarPhaseFactorization.lean` factors the scalar Gaussian fibre
  normalizer into phase and soft-cutoff pieces;
* `R7LogTailScalarPhaseRootAtoms.lean` proves derivative, strict monotonicity,
  root existence/uniqueness, and root identities;
* `R7PhaseThresholdBranchFairnessBridge.lean` proves the phase-regime branch
  fairness dichotomy;
* `R7ScalarManuscriptNormalizerScaleBridgeAtom.lean` proves the manuscript
  rescaling identity;
* `R7ScalarSquareCoordinateAtom.lean` proves the even-square coordinate
  integral identity.

These sharpen the scalar phase and integrability infrastructure but do not
prove the moving-head deficit limit or the full R7 asymptotic constant. R7
remains `priority_unverified`.
