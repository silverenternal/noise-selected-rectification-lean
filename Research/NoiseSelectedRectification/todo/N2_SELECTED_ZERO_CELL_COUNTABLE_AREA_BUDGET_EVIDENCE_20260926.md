# Same-allocation countable area budget for actual selected zero cells

`N2SelectedZeroCellCountableAreaBudget20260926.lean` composes the newly proved **whole-section** selected inverse area formula with the original N2 disjoint promoted allocation. For any subfamily `I` with one common tangent dimension `k`, it proves

`∑' n : I, selectedZeroCellTangentArea n ≤ μHE[k] data.zeroFibre`.

The subfamily may be a rank class; no global common-rank assumption or injectivity of owner labels is used. The geometric proof is literal: each selected zero cell is `nearLevelCanonicalAllocatedCell n ∩ data.zeroFibre`, those sets are measurable and pairwise disjoint, and each whole-section derivative area equals its physical Hausdorff measure. If `μHE[k] data.zeroFibre` is finite, the same checked theorem yields a finite selected-area tail below any positive `δ`.

The finiteness assumption is **not** derived from the existing weighted intrinsic `G_q` budget. These are unweighted selected-inverse tangent areas, so this result does not give the epsilon-uniform physical likelihood majorant, the N1 strict-inverse density identification, or the desired weighted countable `G_q` tail. The failure gate is precisely an infinite `μHE[k]` mass or an index-dependent density distortion with unsummable constants.

Focused check: `lake env lean Research/NoiseSelectedRectification/N2SelectedZeroCellCountableAreaBudget20260926.lean` exited 0. All three printed declarations use only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`.
