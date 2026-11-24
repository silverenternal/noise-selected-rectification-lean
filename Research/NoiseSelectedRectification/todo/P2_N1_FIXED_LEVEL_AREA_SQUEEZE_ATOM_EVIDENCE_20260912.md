# Evidence: fixed-level area-squeeze and Jacobian integral atoms (2026-09-13 refresh)

Focused command (from repository root):

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSFixedLevelHausdorffBounds.lean
```

Exit code: **0** (5.7s).  The file's `#print axioms` output reports only
`propext`, `Classical.choice`, and `Quot.sound` for:

- `exists_compact_borel_inverseTangentSlice_areaSqueeze_cell`;
- `aemeasurable_inverseTangentSliceMetricJacobian_of_continuousOn`;
- `setLIntegral_inverseTangentSliceMetricJacobian_squeeze_of_window`.

No `sorryAx` occurs.  The first theorem packages a single compact Borel owned
cell with positive continuous metric Jacobian, secant bi-Lipschitz bounds, and
the Euclidean-normalized Hausdorff sandwich.  The latter two certify
measurability and the `(1±δ)` Jacobian set-Lintegral squeeze on that same cell.
They remain local certificates; the nonlinear Hausdorff area equality and
global countable-cell assembly are still open, so G2-1 remains `in_progress`.

Boundary verification: a repository search of Mathlib's Hausdorff measure
API finds only Lipschitz image/preimage inequalities (for example
`MeasureTheory.LipschitzOnWith.hausdorffMeasure_image_le`); no nonlinear
injective area identity is available to import.  Consequently this evidence
does not promote A3 or N1, and no project axiom has been introduced to bridge
that gap.
