# Actual normal/tangent cancellation evidence

`P2ActualNormalTangentCancellation.lean` proves
`exists_owned_closedTangentBall_actual_cancellation` directly from the actual
NSR-S data, clean compatibility, local ownership, Gaussian prior, and a
literal stratum point. No chart germ, kernel equality, Gaussian integral or
cancellation identity is supplied by the caller.

The theorem derives a positive closed tangent radius. At every t in that
ball, writing `z=Xi(toLp(p0.fst,t))`, it returns literal stratum membership,
integrability of the full normal Gaussian built from
`fderiv actualRawResidual (p0.fst,t) (u,0)`, and the exact identity

```text
Haar(eRaw) * actualRawMultiplier(p0.fst,t) * integral_u actualNormalGaussian
  = (2*pi)^(normalRank(x)/2)
      * normalGram(actualTangentMap(p0.fst,t)) / data.normalGram(z)
      * (prior.normalizingConstant * data.gaussianWeight(z)).
```

The shared radius is `min rGaussian (rC1/2)`. A pure tangent coordinate
displacement has exactly its tangent distance under `WithLp 2`, so the
closed tangent ball lies strictly inside the owned C1 Euclidean ball. This
supplies target validity, C1 and the inverse/chart germ at every integration
base. Both predecessor identities therefore refer to the same actual point.

The Gaussian predecessor contributes `c_rank * J_B / J_F`. The actual
inverse multiplier contributes `(J_t/J_B) * rho`. Positivity of J_B and J_F
comes from injectivity of their canonical normal restrictions, including
the explicit true/range-selected normal Gram identification. Cancellation
then removes J_B and leaves the actual tangent Jacobian and live prior
density divided by the true forward Gram. Neither Jacobian nor prior is
frozen at the selected centre.

Focused command from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2ActualNormalTangentCancellation.lean \
  -o .lake/build/lib/lean/Research/NoiseSelectedRectification/P2ActualNormalTangentCancellation.olean
```

The final check log is
`todo/G2_ACTUAL_NORMAL_TANGENT_CANCELLATION_CHECK_20260913.log`.
The theorem depends exactly on `propext`, `Classical.choice`, `Quot.sound`.
No new axioms, admitted proofs, integration edits or full build were used.

This is a pointwise normal-integral identity on a derived closed tangent
ball. Integrating it against tangent volume and identifying that integral
with a literal stratum Hausdorff integral remain separate steps. The result
does not extend to arbitrary previously chosen radii or countable tails.
