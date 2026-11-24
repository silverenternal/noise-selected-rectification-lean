# Actual zero-slice weighted Hausdorff area: checked evidence

Source: `P2ActualWeightedSliceArea.lean`.
Blueprint: `G2_ACTUAL_WEIGHTED_SLICE_AREA_BLUEPRINT_20260913.md`.

The exported theorem
`VPSP.P2ActualWeightedSliceArea.exists_owned_actualZeroSlice_weighted_area`
uses only actual clean data, literal ownership, and a stratum point. It
produces one positive radius before the choice of measurable subcell or
weight. For every measurable `cell` inside that closed tangent ball, let
`tau = actualZeroSlice data hclean x`, `n = finrank(tangent space)` and
`J(t) = ENNReal.ofReal(normalGramFactor(actualTangentMap(...,(p0.fst,t))))`.
The theorem proves:

- Every `tau(t)` for `t ∈ cell` lies in the literal stratum.
- `map tau ((H^n.restrict cell).withDensity J) = H^n.restrict (tau '' cell)`.
- For every measurable `w : NSRSAmbient d → ℝ≥0∞`,
  `∫⁻ z in tau '' cell, w(z) dH^n = ∫⁻ t in cell, J(t) * w(tau(t)) dH^n`.

Both Hausdorff measures use the project's actual Euclidean normalization;
the source is the true tangent space and the target is the physical ambient
space. The map is the literal Euclidean local inverse with its actual
normal base coordinate frozen, not an independently selected atlas.
The formula permits infinite nonnegative integrals and has no integrability
or finiteness premise.

The proof first intersects the earlier actual area radius with a smaller
radius providing true slice continuity and actual density continuity. Those
continuity statements are derived from existing C1 and metric-Jacobian
continuity results using the checked local agreement theorem. A measurable
extension outside each subcell is used only inside the measure proof and
removed by almost-everywhere equality for the restricted density measure.
Evaluating its pushforward on arbitrary Borel target sets reduces to the
already checked area equality on measurable source subcells. Mathlib's
`lintegral_map'` and `lintegral_withDensity_eq_lintegral_mul₀` then produce
the weighted formula. No caller-supplied area equality, coordinate map,
Jacobian identity or regularity radius is assumed by the exported endpoint.

Validation from the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/P2ActualWeightedSliceArea.lean > Research/NoiseSelectedRectification/todo/G2_ACTUAL_WEIGHTED_SLICE_AREA_CHECK_20260913.log 2>&1
```

Exit code 0. The exported theorem depends exactly on
`[propext, Classical.choice, Quot.sound]`; there is no `sorry`, added axiom,
or admission. `git diff --check` passes. A normal `.olean` is also generated
for downstream integration.

Scope: this closes nonnegative local weighted area transport. Selecting the
live prior/normalGram weight and joining its real-valued integrability and
normal Gaussian rectangle coefficient are downstream assembly steps.
