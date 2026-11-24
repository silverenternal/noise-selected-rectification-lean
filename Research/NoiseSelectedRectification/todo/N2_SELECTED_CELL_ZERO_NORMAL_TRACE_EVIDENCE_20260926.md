# Actual selected cell: exact zero-normal trace (2026-09-26)

`N2SelectedCellZeroNormalTrace20260926.lean` proves, for every coordinate
point of the **actual disjointified selected cell image**, that the selected
physical inverse lands in the literal target fibre exactly when the first
derived Euclidean normal coordinate equals the frozen target projection.
The proof uses the reciprocal-grid source certificate's stratum recognition
and normal-slice field, the selected inverse/image identity, and the genuine
Euclidean chart right inverse. It does not assume strict Euclidean `Xi`
agreement.

`selectedCell_rawProduct_zeroTrace_eq_zeroNormalSection` packages this as an
exact set equality: the raw product image of the selected zero-fibre trace
is its **same raw image** intersected with the single frozen zero-normal
hyperplane. No replacement rectangle or new allocation is introduced.

The equality identifies the right tangent section for a future charge
comparison. The later `N2SelectedCellLocalTangentArea20260926` theorem
supplies a Hausdorff area identity on its intersection with one derived
positive-radius tangent ball. A full-section/N1 `G_q` identification,
off-fibre normal distortion, and countable weighted summability remain open.

Focused `lake env lean Research/NoiseSelectedRectification/N2SelectedCellZeroNormalTrace20260926.lean`
exited 0. Both printed theorems use only `propext`, `Classical.choice`, and
`Quot.sound`.
