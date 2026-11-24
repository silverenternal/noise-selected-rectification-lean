# N2 selected-cell gap geometry (2026-09-26)

## Artifact and verified result

`N2SelectedCellGapGeometry20260926.lean` uses the actual
`nearLevelCanonicalAllocatedCell`, its exported allocation base, and the
selected `localCOVCellChart`. It proves:

- `isBounded_selectedCellChartImage`: every selected cell lies in its own
  finite reciprocal-grid ball. The actual chart is continuous, hence its image
  of the cell is bounded.
- `affineSheet_zeroFibre_unbounded`: the literal F-side affine-sheet skeleton
  has an unbounded exact zero fibre, using the already verified isometric
  horizontal parametrization.
- `affineSheet_selectedCell_gap_contains_zero`: conditional on an actual
  `HasCanonicalNearLevelNonescape` witness and nonempty zero fibre, for every
  selected index `n`, **`univ \ (chart '' cell)`** contains a point where the
  actual residual is exactly zero.
- `affineSheet_no_positive_selectedCell_gap`: consequently no positive
  pointwise residual barrier exists on `univ \ (chart '' cell)` for this
  affine F-side instance.
- `cell_subset_selectedCellChartImage_of_omission_outside_region`: a claimed
  inclusion `(cell \ chart '' cell) ⊆ allocatedRegionᶜ` forces
  `cell ⊆ chart '' cell`, because the cell already lies in the promoted region.

The last theorem pinpoints why the whole-region cemetery estimate cannot be
applied to a cell's own chart-image omission. Its premise is equivalent to the
very self-coverage result that must first be established.

## Exact scope

The zero-residual point above is in **`univ \ chart '' cell`**. No theorem here
places it in **`cell \ chart '' cell`**. The boundedness argument alone cannot
decide whether that smaller set is empty, nor whether it has cell-specific
near-zero likelihood mass. The actual selected affine chart has a formula-level
horizontal translation symmetry, but the selected strict-IFT source and the
Lindelöf/disjointification choices are not known to transport along the sheet.
Thus the present F-side fields do not provide a proved self-coverage or a
cell-specific energy gap. The affine nonescape witness is kept explicit; its
uniform reciprocal-grid certificate is not currently discharged by this file.

For a valid fixed-cell posterior remainder theorem, the missing input must
control `cell \ chart '' cell` directly (for example, self-coverage, a derived
residual lower bound on that exact set, or a quantitative near-zero prior-mass
bound). A whole-region complement bound does not imply any of these.

## Verification

`lake env lean Research/NoiseSelectedRectification/N2SelectedCellGapGeometry20260926.lean`
passes as a focused check. `#print axioms` for the two terminal theorems reports
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`.

## Execution-ledger entry to integrate

2026-09-26 — N2 selected-cell gap geometry: registered
`N2SelectedCellGapGeometry20260926.lean` and this evidence. Actual selected
chart images are bounded; the affine F-side zero fibre is unbounded, so each
full chart-image complement contains a zero-residual point and has no positive
pointwise gap. The `cell \ chart '' cell` containment in promoted-region
complement would force self-coverage. The smaller inside-cell gap remains
unresolved; no cell-specific likelihood suppression or self-image equality
was inferred. Focused Lean check and foundation-only axiom audit passed.
