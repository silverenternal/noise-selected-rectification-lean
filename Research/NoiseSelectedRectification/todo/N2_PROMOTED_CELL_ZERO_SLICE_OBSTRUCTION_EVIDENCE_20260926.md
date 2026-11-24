# N2 promoted ambient-cell versus exact zero-slice obstruction (2026-09-26)

`N2PromotedCellZeroSliceObstruction20260926.lean` proves two theorems for the **actual** `nearLevelCanonicalAllocatedCell` construction.

1. If the literal zero fibre is nonempty with empty interior, the F-derived positive near-level set is open, contains a zero-fibre point, and contains an off-fibre point. Since the promoted allocation covers this whole near-level set, one actual promoted cell contains an off-fibre point.
2. Therefore no family of sets lying in the exact zero fibre can contain *all* actual promoted ambient cells. In particular, the exact `actualZeroSlice '' cell` images controlled by `N2ActualSliceLocalFiniteDomination20260926` cannot be substituted for the whole actual posterior allocation cells.

Focused `lake env lean` and registered `lake build Research.NoiseSelectedRectification.N2PromotedCellZeroSliceObstruction20260926` pass. `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for both declarations.

This obstruction does **not** say that a promoted cell's **zero-fibre intersection** cannot be decomposed into local slice images. It says the ambient positive-noise cell needs a separate off-fibre normal-tube/physical transport theorem. The correct P0 route is to split exact base and off-fibre tube contributions, derive a local/global physical likelihood envelope, then prove its epsilon-uniform weighted budget. The previous proposed step “put every actual promoted cell inside an F-derived local zero-slice area ball” is impossible under the stated empty-interior hypothesis and is retired as a direct route.
