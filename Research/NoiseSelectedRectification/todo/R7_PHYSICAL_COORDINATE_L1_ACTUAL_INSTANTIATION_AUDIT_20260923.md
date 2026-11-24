# R7 physical-coordinate `L1` map-transport instantiation audit (2026-09-23)

**Disposition: strict `R7PhysicalCoordinateL1MapTransport20260923` coordinate-map
instantiation remains blocked by an interface-direction mismatch.** This is
not the already closed literal physical common-reference partition and not the
separate tagged natural-reference `D`/`Q` problem.

## Exact old premise

`R7PhysicalPosteriorCoordinateTVBridge20260923` asks for

```lean
∀ n, ∫ x, ‖p n x - q n x‖ ∂μ =
  2 * (criticalPostRootTailMass n T / normalizer n)
```

and its map-factorization helper additionally asks for a coordinate reference
`κ`, a map `Ξ : A → X`, and

```lean
Measure.map Ξ κ = μ
(fun a => ‖p (Ξ a) - q (Ξ a)‖) =ᵐ[κ] coordinateError
∫ coordinateError ∂κ = 2 * tail / normalizer.
```

Thus `Ξ` must point **from a coordinate reference to the physical density
space** on which `p` and `q` are evaluated.

## Newly closed model-specific equality

The previous audit was stale: the literal selected-head candidate is now
present, and a minimal model-specific atom was added:

`R7PhysicalCoordinateL1Instantiation20260923.lean`

It compiles with no `sorryAx` and proves, for the positive critical-root
successor index,

```text
∫ ‖physicalPosteriorDensity(n+1) - physicalCandidateDensity(n+1,T)‖
  d(volume × volume)
= 2 * criticalPostRootTailMass(n+1,T) / scalarEquation49K(n+1,1/2).
```

The proof composes only two exact registered results:

1. `R7SelectedRootDensityPartition20260923` gives the physical common-
   reference discrepancy as twice the omitted posterior mass.
2. `R7SelectedRootPhysicalPosteriorTailEndpoint20260923` identifies that
   omitted mass with `criticalPostRootTailMass / scalarEquation49K`, including
   cancellation of the physical `exp(-L)/sqrt(2*pi)` prefactor.

So the old bridge's *density equality* is now available after successor
reindexing, with `normalizer = scalarEquation49K`. This is an equation-(49)
coordinate-tail identification; it does not establish a new tagged-coordinate
change of variables.

## Why the actual map transport is still not instantiated

The registered geometric map is

```lean
r7PhysicalToTaggedMap : (ℝ × ℝ) → ((ℝ × ℝ) × ℝ)
```

and the available theorems push the physical posterior and candidate
**forward** to tagged measures. That direction proves measure representations,
but it cannot fill `Measure.map Ξ κ = scalarPhysicalReferenceMeasure` in the
old helper with `κ` equal to the tagged reference: such an `Ξ` would have to
be a measurable inverse/reconstruction from tagged coordinates back to the
physical `(x,y)` density space.

No current registered object supplies all of the following:

- a tagged-support measurable reconstruction map, including its zero-fibre
  convention;
- its pushforward identity back to `scalarPhysicalReferenceMeasure` (or a
  correctly weighted physical density reference);
- an a.e. pullback formula for the separately normalized candidate density;
- the resulting coordinate error integral.

The forward tagged pushforward and the tagged `withDensity` representations
cannot reverse this direction automatically. In particular, using ambient
three-dimensional Lebesgue would be wrong because the real sign coordinate is
singular; the tagged natural reference is a pushforward measure.

A tautological instantiation with `κ = scalarPhysicalReferenceMeasure` and
`Ξ = id` is possible after the new equality, but it does not transport through
a coordinate map and therefore does not close the requested map-transport
interface.

## Remaining API mismatch in the old convergence wrapper

The generic wrapper requires `∀ n, 1 ≤ normalizer n`. For the actual choice
`scalarEquation49K (n+1,1/2)`, the current registered result is only
`eventually_one_le_scalarEquation49K_critical`, which is exactly what is
needed for convergence but does not meet that stronger all-index hypothesis.
The new equality uses successor indices because the selected-head positivity
certificate is registered there. Therefore no direct invocation of the old
all-index wrapper was added.

A future strictly aligned closure needs either an eventual-version of the
wrapper plus an explicit successor reindexing, or the tagged reconstruction
and weighted reverse-pushforward certificates listed above. Neither should be
replaced by an unproved inverse or a same-normalizer truncation.
