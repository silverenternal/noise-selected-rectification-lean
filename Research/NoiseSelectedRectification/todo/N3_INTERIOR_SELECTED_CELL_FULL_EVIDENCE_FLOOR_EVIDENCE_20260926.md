# Full evidence floor from one genuine interior selected cell

`N3InteriorSelectedCellFullEvidenceFloor20260926.lean` upgrades the actual selected-cell positive floor of `N3SelectedCellInteriorRectangle20260926` to the **full** Gaussian evidence without assuming a fixed-cell limit. An interior clean-stratum zero point gives a constant `c>0` such that eventually `c ε^normalRank(x) ≤ energyGapEvidence mu (residualEnergy data) ε`. The proof multiplies the selected-cell normalized lower bound by the positive noise power and uses nonnegativity and integrability of the actual residual Gaussian likelihood to compare that cell integral with the full prior integral.

The local theorem retains the interior-point hypothesis. The second checked theorem composes `N3CanonicalFirstSourceZeroIncidence20260926.exists_zero_stratum_point_in_first_cell_interior`, so the **actual first canonical cell supplies that point without an extra incidence premise** and the full evidence has a positive floor at its centre's normal rank. This does not identify the minimum normal rank, prove a fixed-cell limit, or provide posterior numerator/common-tail estimates.

Focused `lake env lean Research/NoiseSelectedRectification/N3InteriorSelectedCellFullEvidenceFloor20260926.lean` exited 0. Both printed theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.
