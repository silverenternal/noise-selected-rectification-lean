# G1-2/G2-2 conditional-bridge composition audit

Status: **blocked at two explicit geometric premises; no parent promotion.**

## Objects rechecked

Two current Lean interfaces were replayed from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocationBudgetBridge.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalBorelSubcellCOV.lean
```

Both pass and print only `propext`, `Classical.choice`, and `Quot.sound`.
The first proves a conditional rescaled budget for each literal canonical
allocated cell; the second proves Borel-image and ambient square
change-of-variables facts for a Borel subcell of one canonical source.

## Why the two interfaces do not compose to G1-2 or G2-2

`allocatedCell_integral_le_rescaled_intrinsic_budget` requires both:

1. `hcell_localized`: every `nearLevelCanonicalAllocatedCell n` lies in the
   prescribed `smallRadiusSet rho c epsilon`; and
2. `hbase_le`: the selected ambient integrand is pointwise bounded by
   `rho^q * gq` almost everywhere for a literal integrable `gq`.

The allocation API supplies only Borelness, disjointness, coverage of the
near-level region, and containment in `canonicalPhysicalRegion`. It contains
no relation to an arbitrary `rho`, `c`, or `epsilon`; the earlier targeted
search in `G2_2_NEARLEVEL_LOCALIZATION_GAP_EVIDENCE_20260913.md` recovered no
such implication. Thus the conditional budget theorem cannot be instantiated
from NSR-S data alone.

Independently, the square-COV theorem applies to an ambient Borel subset of a
single source and yields a full-dimensional determinant formula. It neither
constructs a normal/tangent product preimage for the disjointified allocated
cell nor identifies its zero-normal trace with its allocated Hausdorff slice.
It therefore cannot establish a uniform inequality of the required form

```text
epsilon^(-normalRank) * physicalMass(allocatedCell n, epsilon)
  <= C * sliceCharge(n).
```

The per-source rank theorem only gives a finite constant `K_n` for each fixed
cell. It supplies neither summability of `K_n` nor comparison to
`sliceCharge(n)`, so it cannot replace this same-cell coarea premise.

## Disposition

The route “instantiate the existing allocation-budget bridge using canonical
Borel COV” is retired as an immediate G1-2/G2-2 completion path. This does
not retire the target theorem. The surviving next mathematical obligation is
a relative coarea restriction for an arbitrary Borel subset of a canonical
product chart, with normal-fibre disintegration and a literal allocated
Hausdorff-charge comparison. Its output must also supply a tail-usable
coefficient or absorb that coefficient in the one intrinsic `G_q` budget.

Until that theorem is proved, G1-2 and G2-2 remain `in_progress`.
