# R7 matrix and asymptotic registration (2026-09-18)

Eight independently checked modules are now registered without `sorryAx`:

* `R7CriticalHeadPrimitiveIntervalIntegralAtom.lean` gives the interval
  integral/primitive identity;
* `R7CriticalNormalizerNatAsymptoticAtom.lean` proves the natural-cutoff
  normalizer/log asymptotic;
* `R7CriticalRootNatAsymptoticAtom.lean` proves critical-root growth;
* `R7DiagonalGaussianIntegral.lean` proves the scalar diagonal Gaussian
  integral;
* `R7MatrixGaussianKernelReduction.lean` reduces matrix Gaussian energy to
  Gram energy and gives a kernel bound;
* `R7MatrixGramDeterminantBranchWeightBridge.lean` identifies determinant branch
  weights and the branch-fairness obstruction;
* `R7MatrixSoftCutoffLeanAtom.lean` proves spectral soft-cutoff bounds;
* `R7SoftCutoffTailVanishBridge.lean` gives the corresponding scalar upper
  estimate.

These results strengthen scalar asymptotics and matrix/soft-cutoff algebra,
but do not prove the global nonlinear/matrix NSR-S theorem or the moving-head
constant. R7 remains `priority_unverified`.
