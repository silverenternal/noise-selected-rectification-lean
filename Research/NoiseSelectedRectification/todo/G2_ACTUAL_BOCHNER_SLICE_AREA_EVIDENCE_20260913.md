# Actual Bochner slice area and live coefficient: checked evidence

Source: `P2ActualBochnerSliceArea.lean`.
Blueprint: `G2_ACTUAL_BOCHNER_SLICE_AREA_BLUEPRINT_20260913.md`.

Checked exports:

- `exists_actualSlice_continuous_density_closedBall`: one derived positive
  closed tangent ball carries continuity of both the actual Euclidean
  zero-slice and its actual tangent Gram density.
- `exists_owned_actualZeroSlice_bochner_area`: on every measurable subcell
  of a common positive closed ball, for every measurable real weight `w`,
  image-side `IntegrableOn w` against actual ambient Euclidean Hausdorff
  measure is equivalent to source-side `IntegrableOn (J * w ∘ tau)` against
  canonical tangent volume. Their real Bochner set integrals are equal.
- `measurable_actualLiveSliceWeight`: the actual weight
  `(prior.normalizingConstant * data.gaussianWeight z) * psi z /
  data.normalGram z` is measurable for every measurable test `psi`.
  Measurability of the live Gram uses the existing finite-pivot normal-Gram
  theorem, not an unjustified global continuity assertion.
- `exists_actualTangentCoefficient_eq_hausdorff_integral`: there is one
  positive cap such that every `r ≤ cap` and every measurable real test
  satisfy the exact equality
  `actualTangentCoefficient = (2*pi)^(normalRank(x)/2) *
  ∫_(actualZeroSlice '' closedBall) actualLiveSliceWeight dH^n`, where `n`
  is the intrinsic finrank of the actual tangent domain.

The source measure conversion is exactly
`InnerProductSpace.euclideanHausdorffMeasure_eq_volume` in that tangent
space. The density is finite and nonnegative, so Mathlib's finite
withDensity integral and integrability equivalence theorems apply. The
image map and density come from the previously proved actual weighted
Hausdorff pushforward; no area equality, normal/tangent Jacobian equality,
caller-selected atlas or radius is an endpoint premise.

The signed integral equality is valid under Mathlib's usual totalized
Bochner integral convention even without integrability. The theorem also
exports the exact integrability equivalence, so a concrete source or target
`IntegrableOn` certificate transfers to the other side. This node does not
claim that arbitrary measurable tests are integrable. Continuous-test
integrability and the final same-cap DCT assembly can use existing compact
geometry or Fubini certificates downstream.

Validation from the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/P2ActualBochnerSliceArea.lean > Research/NoiseSelectedRectification/todo/G2_ACTUAL_BOCHNER_SLICE_AREA_CHECK_20260913.log 2>&1
```

Exit code 0. All four exports report exactly
`[propext, Classical.choice, Quot.sound]`. There is no admission or added
axiom. `git diff --check` passes. A normal `.olean` is generated for use by
the final coefficient/limit assembly. Previously delivered sources were
not modified during the concurrent release build.
