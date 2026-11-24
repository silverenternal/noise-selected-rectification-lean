# Actual physical rectangle: intrinsic test limit checked

Source: `P2ActualPhysicalIntrinsicLimit.lean`.
Blueprint: `G2_ACTUAL_PHYSICAL_INTRINSIC_LIMIT_BLUEPRINT_20260913.md`.

The exported theorem
`VPSP.P2ActualPhysicalIntrinsicLimit.exists_actualPhysicalRectangle_intrinsic_test_limit`
accepts actual NSR-S data, clean compatibility, literal stratum ownership,
a compatible Gaussian prior and a point in that stratum. It derives one
positive rectangle radius before the choice of continuous test.

For every continuous real test `psi`, on that same actual physical domain,

`epsilon^(-normalRank(x)) * ∫_(Xi '' actual product rectangle)
 psi(z) * residualGaussianLikelihood(data,epsilon,z) dmu`

converges as positive `epsilon → 0` to

`(2*pi)^(normalRank(x)/2) * ∫_(actualZeroSlice '' tangent closedBall)
 (prior.normalizingConstant * data.gaussianWeight(z)) * psi(z)
 / data.normalGram(z) dH^n(z)`.

Here `Xi` is the actual Euclidean rank-selected local inverse; the physical
rectangle is its literal image of `WithLp.ofLp`'s preimage of the normal and
tangent closed balls. The limiting image is the literal zero-slice of that
same inverse. `n` is the intrinsic finrank of the actual tangent domain, and
`H^n` is the project's Euclidean Hausdorff measure. No residual Haar factor,
projected-residual Gram or ambient square determinant remains in the limit.

Radius accounting is explicit:

1. Derive `areaCap > 0` where the actual tangent coefficient has its
   Hausdorff identification for every smaller radius.
2. Derive `cancelCap > 0` for the actual Gaussian/Jacobian cancellation.
3. Invoke the capped weighted-integrable DCT at `min areaCap cancelCap`.
   It returns the only radius `r`, its two cap inequalities, full product
   C1/target/agreement geometry, signed integrability and the weighted limit.
4. Use that same `r` in normal-first Fubini, the pointwise cancellation,
   Bochner area identification, weighted local COV, and exact Haar/affine
   normal rescaling.

The Fubini step consumes full signed-integrand integrability from DCT;
the moving continuous test is not replaced by its base value. No area,
COV, Jacobian identity, chart, auxiliary radius or limit coefficient is
supplied by the caller. All previously audited modules remain unchanged.

Validation from the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/P2ActualPhysicalIntrinsicLimit.lean > Research/NoiseSelectedRectification/todo/G2_ACTUAL_PHYSICAL_INTRINSIC_LIMIT_CHECK_20260913.log 2>&1
```

Exit code 0. The exported theorem reports exactly
`[propext, Classical.choice, Quot.sound]`. There is no `sorry`, admission,
or added axiom. The large assembly theorem uses a local
`maxHeartbeats 800000` setting after the default 200000 budget was exhausted.
`git diff --check` passes, and a normal `.olean` is generated for integration.

Scope boundary: this is a local positive-radius physical rectangle theorem
for a literal stratum point. Countable chart disjointization, global
domination/summation and global posterior normalization are not asserted by
this node. Signed-area integrability transport is available in the preceding
Bochner module; this final endpoint exports the physical integral limit.
