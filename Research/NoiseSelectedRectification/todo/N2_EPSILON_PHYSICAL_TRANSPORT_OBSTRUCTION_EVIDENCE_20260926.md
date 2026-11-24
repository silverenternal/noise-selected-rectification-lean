# N2 epsilon-dependent physical transport obstruction (2026-09-26)

## Scope

Second-stage NSR-S only.  This audit checks whether the existing intrinsic
`G_q` budget can instantiate the epsilon-dependent `Spec` caller in
`N2NSRSPhysicalSpecFromGqBudget20260926.lean`.

## Verified available atoms

* `P2NSRSCanonicalSourceRankBound.exists_canonicalAllocatedCell_mass_le_noise_pow_rank`
  proves, for each allocated source cell, a bound
  `∫ residualGaussianLikelihood dμ ≤ K_n ε^rank` for `ε > 0`.
* `P2NSRSPhysicalSpecFromGqBudget20260926.physicalSpec_of_gq_budget` still
  requires a physical Hausdorff-density `g ε` with (i) a.e.
  `g ε / profileScale ε ≤ ENNReal.ofReal G_q`, and (ii) a per-cell
  Hausdorff integral bound by `profileScale ε * ownerMass`.
* The affine envelope theorem
  `N2AffinePointwiseUnitEnvelope20260925.affineExplicitFibrewisePhysicalWeight_le_one`
  gives only `physicalWeight ≤ 1`; it does not compare this weight to `G_q`.

## Precise obstruction

The source-rank estimate integrates the residual likelihood against a Gaussian
prior measure `μ`; `Spec` integrates an arbitrary physical density against
`euclideanHausdorffMeasure k`.  The files above contain no theorem transporting
`μ` to the `k`-dimensional Hausdorff measure on the allocated physical slice.
The missing transport must supply, on each slice, all of:

1. a measurable epsilon-dependent physical density `g ε`;
2. a normal/COV Jacobian identity (including the zero-fibre or Hausdorff
   identification);
3. an a.e. comparison `g ε / profileScale ε ≤ G_q`;
4. the resulting Hausdorff per-cell integral bound.

The affine pointwise bound cannot fill (3): `G_q = gaussianWeight /
normalGram * certificateFactor`, and the current API has neither a uniform
upper bound for `normalGram` on a canonical allocated slice nor an identification
of that slice with the affine physical cell.  Replacing `G_q` by `1` would
change the owner budget and is not a valid instantiation of the current
`Spec`.

## Reproduction / validation

```sh
lake env lean N2NSRSPhysicalSpecFromGqBudget20260926.lean
lake env lean P2NSRSCanonicalSourceRankBound.lean
lake env lean N2AffinePointwiseUnitEnvelope20260925.lean
```

All three compile.  No existing declaration has the required measure-change
and pointwise domination type.  Therefore the epsilon-dependent physical
caller remains explicitly blocked; no generic theorem was weakened or claimed
as a main result.

## Next concrete middleware

A valid closure needs a new theorem for a *fixed physical slice* proving a
Hausdorff/COV identity and a local bound on `normalGram` (or directly on the
Jacobian ratio), followed by conversion of the source-rank `ε^rank` estimate
through that identity.  Until those hypotheses are supplied, this item is
`blocked` rather than `completed`.
