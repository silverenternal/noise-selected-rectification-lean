# Affine certified-cell fixed likelihood limit (2026-09-27)

**State:** passed under the explicit a.e. trace condition, including a
normal-window product subclass. The construction-specific ball-provenance
successor now proves the trace for one actual certified affine allocation;
automatic trace for every abstract certified-allocation inhabitant is false
at the level of its retained fields.

## Lean-facing object and minimal trace hypothesis

For a measurable ambient cell `S` of the literal affine plane, let
`C := affineSheetGlobalProductCoordinateInv ⁻¹' S`, a measurable set in the
global physical normal–tangent product frame. The actual cell mass is
`∫ z in S, residualGaussianLikelihood ... epsilon z ∂standardGaussianPrior`.
The target coefficient is the already proved physical Gaussian charge
`(Measure.map affineSheetHorizontalParam (gaussianReal 0 1))
  (S ∩ zeroFibre)`.

The weakest DCT-facing condition is almost-everywhere convergence, with
respect to the shared normal×tangent Lebesgue measure, of the moving cell
indicator:

```text
∀ᵐ (u,t), Tendsto
  (fun epsilon => if (epsilon*u,t) ∈ C then (1:ℝ) else 0)
  (𝓝[>] 0)
  (𝓝 (if (0,t) ∈ C then (1:ℝ) else 0)).
```

This says exactly what the DCT needs; it does not assert a global boundary
condition. A convenient stronger sufficient condition is that for almost
every tangent `t`, `(0,t) ∉ frontier C`. Then continuity of the normal ray
makes membership eventually constant for every normal `u`.

## Atomic proof path

1. Apply `map_affine_fullLikelihood_eq_commonLebesgueDensity` to the *actual*
   ambient set `S` through the literal affine global product coordinate.
   The chart and its inverse are continuous; no proxy cell is introduced.
2. Convert the nonnegative real restricted integral to that mapped measure.
   Rescale only the normal coordinate, producing the moving indicator and the
   common density `gaussianPDFReal 0 1 (epsilon*u) * exp(-u²/2) *
   gaussianPDFReal 0 1 t`.
3. The density is dominated by the integrable zero-normal Gaussian product.
   Combine pointwise PDF convergence with the a.e. indicator trace condition
   and apply dominated convergence.
4. Factor the limit by Fubini. The normal factor is exactly `1`, as proved in
   `N2AffineCertifiedPhysicalCoefficient20260927`; the remaining tangent
   integral is the same `affineCertifiedPhysicalCoefficient A i`.

These steps are implemented in
`N2AffineCertifiedCellTraceDCT20260927.lean` and
`N2AffineCertifiedCellActualLimit20260927.lean`. The final theorem
`tendsto_affine_certifiedCell_likelihood_div_epsilon` is a real likelihood
limit on `A.anchored.ambientCell i`, not a product-coordinate proxy. The
normal-window specialization is
`tendsto_affine_certifiedCell_likelihood_div_epsilon_of_normalWindow`.
If every cell in one certified allocation satisfies the a.e. trace,
`exists_eventual_affine_certifiedHead_fullEvidence_dist_lt` combines the
proved full evidence limit, all fixed-cell limits, physical-coefficient
`HasSum = 1`, and `N2MassConservationFiniteHeadTail20260927` to obtain an
actual finite-head approximation. This theorem uses the physical coefficient,
not the unequal closed-grid `G_q` budget.

## Verifiable subclass and failure gate

For any measurable tangent set `T` and a normal interval `Ioo a b` with
`a < 0 < b`, the cell `Ioo a b ×ˢ T` satisfies the indicator trace condition
at **every** `(u,t)`: sufficiently small positive epsilon puts `epsilon*u`
inside the normal interval, while tangent membership is constant. An interval
whose closure misses zero gives the analogous zero limit. Intersections and
finite disjoint unions of such normal-window product cells preserve the
condition. This is a directly checkable subclass, unlike an arbitrary Borel
certified ambient cell.

## Verification

The trace module was compiled to its object file for the downstream import;
then focused
`lake env lean Research/NoiseSelectedRectification/N2AffineCertifiedCellActualLimit20260927.lean`
passed. Both trace-module `#print axioms` reports and all six actual-limit
reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

Without a trace condition the assertion is false: take a measurable normal
set accumulating at zero in alternating intervals and cross it with a
positive tangent set. Its indicator along a fixed nonzero normal ray has no
limit as epsilon tends to zero. Pairwise disjointness and zero-fibre coverage
of certified cells do not exclude this off-fibre oscillation.
