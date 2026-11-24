# G2 periodic isolated rank-selected algebra evidence

Status: **completed F-side algebra atom**.

`P2NSRSPeriodicIsolatedRankSelectedAlgebra.lean` proves at every isolated
periodic root that:

```text
range D(derivativeRangeResidual) = top
ker   D(derivativeRangeResidual) = bottom.
```

The range result uses the existing F-derived submersion theorem.  The kernel
result first rewrites with the proved exact projected-residual kernel identity,
then applies the actual periodic derivative injectivity theorem.  No stratum
dimension or tangent-zero assumption is introduced.

Consequently the F-derived Euclidean rank-selected coordinate has no tangent
factor at an isolated root.  The remaining root-to-root transport problem is
entirely normal: its derivative matrix has the explicit `pi * (-1)^n` first
factor documented in the uniform-equivariance blocker.  This does not itself
prove localInverse equivariance or a uniform radius.

Verification is recorded in
`G2_PERIODIC_ISOLATED_RANK_SELECTED_ALGEBRA_CHECK_20260914.log`; both axiom
reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
