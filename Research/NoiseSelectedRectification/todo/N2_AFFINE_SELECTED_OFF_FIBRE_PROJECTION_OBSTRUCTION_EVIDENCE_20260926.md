# N2 affine selected off-fibre tangent projection: atomic obstruction (2026-09-26)

## Exact target and dependency

The whole-cell bound in `N2SelectedCellOffFibreWeightedMajorant20260926.lean`
requires a measurable tangent base `B_n` containing the tangent projection of
`L '' selectedCellChartImage ... n`, together with a summable weighted charge
of these bases. The existing same-allocation Gq theorem
`N2AffineSelectedZeroSectionGqBudget20260926.lean` controls only the zero-normal
section of each selected cell. The proposed shortcut was to take `B_n` equal
to that same selected zero section.

## Falsification gate

`N2AffineSelectedOffFibreProjectionObstruction20260926.lean` proves a direct
two-disc counterexample to the set-theoretic shortcut. Both raw sources are
unit discs centred on the horizontal zero fibre. After subtracting the first
source from the second, `(0, 9/10)` remains in the later selected cell while
`(0, 0)` has been removed. Hence its tangent projection contains `0` but its
selected zero section does not. The actual NSR-S allocation also uses
`disjointifyCover` on zero-fibre-centred local balls; the model shows that this
construction alone cannot imply the needed containment. It does **not** prove
that the noncomputably selected actual affine enumeration realizes these two
specific discs.

## Verification and status

From the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2AffineSelectedOffFibreProjectionObstruction20260926.lean
```

This exits 0. `#print axioms` for
`no_same_selectedZeroSection_base_containment` reports only `propext`,
`Classical.choice`, and `Quot.sound`.

Status: **failed shortcut**, while the requested actual-affine family of
measurable bases with summable weighted charges remains **blocked**. A viable
successor must either control projected raw-source overlap quantitatively,
assign each off-fibre point to a different owned tangent charge, or bound the
off-fibre discrepancy by a separate summable remainder. A closed tangent
projection of each individual bounded image is measurable and contains that
image, but boundedness by itself supplies no countable Gq budget.
