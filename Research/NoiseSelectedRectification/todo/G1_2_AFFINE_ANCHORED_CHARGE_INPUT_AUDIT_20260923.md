# G1-2 affine anchored charge-input audit

The three remaining inputs of
`anchored_actualSliceArea_le_assigned_sliceCharge` were checked separately for
the affine sheet.  This is an applicability audit, not an affine composition
claim.

| input | available affine evidence | remaining issue |
|---|---|---|
| live `G_q` density floor | `G2_2LocalIntrinsicGqDensityFloor20260923.exists_local_rankLocus_ennreal_density_floor_at_stratum_anchor` applies at any affine zero-fibre anchor; `affineSheet_normalRank_eq_one` makes its rank locus the whole ambient plane | the theorem returns a local neighbourhood `U`; the anchored cells are not proved contained in that `U`, even with an `AnchoredCanonicalSliceBridge` |
| canonical-label dimension equality | the affine skeleton has index type `Unit`; choosing `stratumDim := fun _ : Unit => 1` makes every canonical label have dimension `1` definitionally | the actual Hausdorff dimension `n` exported by the anchored area assembly is existential and has not been identified as `1` in the registered theorem, so this does not by itself match `hdim` |
| Hausdorff area identity | `exists_affineSheet_zeroFibreAnchoredSliceAllocation` supplies a global countable tangent-cell area reassembly for some `n`; each individual slice can tautologically be assigned its own Hausdorff measure as `localArea` | no theorem identifies the assembly's `n` with the canonical label dimension or supplies the density-floor neighbourhood containment for each chosen child |

Thus each family has partial evidence, but the three cannot currently be
combined for the affine anchored allocation.  The first concrete missing
bridge after an `AnchoredCanonicalSliceBridge` is per-child containment in the
local floor neighbourhood returned at its centre (or a stronger floor on the
entire anchored slice).  The canonical nonescape/bridge witness is also still
unavailable, so no affine full composition is asserted.

Relevant focused modules were previously replayed successfully:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2LocalIntrinsicGqDensityFloor20260923.lean
lake env lean Research/NoiseSelectedRectification/G1_2AffineSheetAnchoredAllocation20260923.lean
lake env lean Research/NoiseSelectedRectification/G1_2AnchoredCanonicalSliceChargeComposition20260923.lean
```
