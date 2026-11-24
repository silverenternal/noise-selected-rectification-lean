# Empty-slice Gaussian domination obstruction

`P2NSRSEmptySliceDomination.lean` proves two statements for the actual
`nearLevelCanonicalAllocatedCell` and the actual intrinsic `sliceCharge`:

1. `physicalCellMass_pos_iff_volume_pos`: the lintegral of
   `ofReal (c * gaussianWeight x * residualGaussianLikelihood data epsilon x)`
   over the unchanged canonical cell is positive exactly when that cell has
   positive ambient volume, assuming `c > 0`. The proof derives measurability
   and full support from the actual two exponential factors. It does not
   assume a mass function or a mass lower bound, and works even for cells
   whose interior is empty.
2. `no_ownSlice_domination_of_empty_slice`: if this actual cell has positive
   volume and its actual labelled zero slice is empty, no coefficient `K`
   can satisfy `physicalCellMass ≤ K * ofReal(epsilon^q) * sliceCharge`.
   The intrinsic charge vanishes by measure evaluation on the empty set;
   the actual positive Gaussian mass is derived by the first theorem.

Both statements apply at every positive noise. They are actually valid for
any real epsilon under Lean's totalised likelihood definition, because the
strict exponential positivity argument does not use a small-noise limit.
The no-domination statement allows arbitrary ENNReal `K`, hence in
particular rules out every finite constant. No hypothesis of finite global
budget is needed for this local obstruction.

Focused command from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSEmptySliceDomination.lean \
  -o /tmp/P2NSRSEmptySliceDomination.olean
```

Exit 0; `todo/G2_2_EMPTY_SLICE_DOMINATION_CHECK_20260913.log` records both
axiom checks, each exactly `propext`, `Classical.choice`, `Quot.sound`.
The current source of its new `P2NSRSCanonicalSliceCharge` dependency was
compiled into the project OLean before this focused build.

## Scope and next decision

This is a checked necessary-condition obstruction, not an existence theorem
for an empty-slice positive-volume cell in the particular classically chosen
canonical cover. No such existence claim is made. Conversely, the present
cover construction has not been shown to make every empty-slice cell
volume-null. A universal own-slice budget bound requires that property (and
much more for nonempty slices). If it fails, the valid alternative must
redistribute ambient contributions across justified base charges or alter
the physical allocation with a proved transport law; intrinsic slice
summability alone cannot repair the estimate. G2-2 remains `in_progress`.
