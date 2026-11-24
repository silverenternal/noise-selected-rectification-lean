# G1-2 ambient finite-head / finite-rectangle exhaustion audit (2026-09-14)

Status: **failed as an unconditional route; conditional route identified.**

## Question

Set

```text
A = nearLevelCanonicalAllocatedRegion(data, hclean, howner, hnonescape, hne)
H = nearLevelAllocatedSourceHead(data, hclean, howner, hnonescape, hne, head)
  = A intersect canonicalSourceHeadRegion(data, hclean, howner, head)
R = union (y in t), R_y.
```

Here `head` is selected from compact stratum cores and `R_y` are the finite
F-derived charge rectangles. The proposed weaker ambient bridge is

```text
H intersect residualNearLevelSet(data, delta) subset R.             (E)
```

for some positive `delta`. It permits a residual-dependent portion of `H` to
remain for the tail, but it is still not derivable from the current APIs.

## Checked declarations

`P2NSRSNearLevelPhysicalAllocation.residualNearLevelSet` is exactly
`{z | norm (data.residual z) < delta}`. Its theorem
`residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion` proves only
coverage by `A` at the global nonescape level.

`P2NSRSFiniteSourceHeadRefinement.nearLevelAllocatedSourceHead` defines `H`
as above. Its theorems give Borelness and exact `head + tail` reassembly, but
no residual localization inside `H`.

`P2ActualPhysicalRectangleCoreCover.
exists_finset_actualPhysicalChargeRectangles_cover_compact_stratum_core`
returns only `K subset R` for a supplied compact subset `K` of one literal
stratum. Its companion
`exists_open_neighborhood_subset_actualPhysicalChargeRectangle` gives an
open neighbourhood of each selected base point. Neither declaration mentions
`A`, `H`, a residual threshold, or a null complement.

`P2NSRSIntrinsicGqBudgetHead.
exists_budget_selected_finite_stratum_cores_and_source_head` provides compact
`K alpha` and finite `head` with `K alpha subset canonicalSourceHeadRegion`.
It does not prove `zeroFibre intersect H subset union_alpha K alpha`, much
less (E).

The modules `P2NSRSNearLevelPhysicalAllocation`,
`P2NSRSFiniteSourceHeadRefinement`, `P2ActualPhysicalRectangleCoreCover`, and
`P2NearLevelGapCounterexample` all typechecked on 2026-09-14. Their printed
axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Exact missing condition

For positive `delta`, (E) is equivalent to

```text
forall z, z in H and z notin R -> delta <= norm (data.residual z). (G_H,R)
```

Thus the minimal pointwise additional premise is a relative positive residual
gap on the unassigned finite-head portion. The equivalent a.e. premise is

```text
mu ((H intersect residualNearLevelSet(data, delta)) \ R) = 0.     (AE_H,R)
```

Neither `G_H,R` nor `AE_H,R` is an output or assumption of the reviewed
modules. Borelness and finite disjointification alone imply neither.

A sufficient construction condition is: there is compact `C` with
`H subset C`, `zeroFibre intersect C subset interior R`, and continuous
residual. Then the compact set `C \ interior R` has no zero-residual point,
so its residual norm has a positive minimum and yields `G_H,R`. Existing
finite source heads are finite unions of open local sources, not compact
ambient sets; the intrinsic budget instead controls weighted zero-fibre
remainders. This sufficient route is not available yet.

## Falsification

First, the compact-core result permits a proper core. In the clean model
`F(u,v)=v`, take

```text
K = {(0,0)}, H = ball((0,0), 2), R = closedBall((0,0), 1/4).
```

Then `K subset R`, and `R` contains an open neighbourhood of the selected
base, but `(1,0) in H \ R` has residual zero. Hence (E) fails for every
positive `delta`. This directly refutes promoting compact-core coverage to
ambient finite-head exhaustion from the present conclusion shape.

Second, `P2NearLevelGapCounterexample.lean` formally proves that
`gapOnlyForward(x,y) = y * gapOnlyFactor(x,y)` has one smooth zero fibre,
uniformly nonzero normal derivative there
(`fderiv_gapOnlyForward_on_zeroFibre_surjective` and
`gapOnlyFactor_on_zeroFibre_lower`), but arbitrarily small residual outside
every fixed normal strip
(`exists_gapOnly_near_level_outside_normalStrip` and
`no_positive_residual_gap_outside_gapOnlyNormalStrip`). It is not claimed to
satisfy the separately assumed NSR-S global nonescape predicate. It proves
why local F/IFT rectangle facts cannot manufacture `G_H,R`; global nonescape
uses a countable allocation and supplies no finite-head promotion.

## Consequence

Finite rectangles may presently be used only on `H intersect R` or on the
already defined restricted core neighbourhood. Replacing `H` by finite
rectangle pieces needs a proof of `G_H,R` or `AE_H,R`. A `G_q` bound on
omitted fibre mass is not an ambient residual gap or a finite-noise null-set
claim.

The next valid atom must either derive `G_H,R` from compact ambient
localization, prove `AE_H,R` for the actual finite-noise measure with an
independent complement estimate, or retain exact source-head/tail reassembly
and bound the non-rectangle region separately. G1-2 and G2-2 remain
`in_progress`; no allocation, coarea, charge, or posterior gate is closed.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSNearLevelPhysicalAllocation.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteSourceHeadRefinement.lean
lake env lean Research/NoiseSelectedRectification/P2ActualPhysicalRectangleCoreCover.lean
lake env lean Research/NoiseSelectedRectification/P2NearLevelGapCounterexample.lean
```

All exited zero on 2026-09-14.

