import Research.NoiseSelectedRectification.P2NSRSFixedLevelSlice

/-!
# N1 fixed-slice tangent-cell compactness atom

This project-specific wrapper records that the closed tangent cell used by the
fixed-level inverse slice is compact, Borel, and nonempty at positive radius.
It supplies only the domain-side topological premise for later area work; no
area/coarea or Hausdorff identity is asserted.
-/

namespace VPSP.P2N1FixedSliceTangentCellAtom

open Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSFixedLevelSlice

noncomputable section

/-- The positive-radius tangent cell for the actual fixed-level inverse slice
is compact, Borel, and nonempty. -/
theorem exists_compact_borel_nonempty_tangentCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) {r : ℝ} (hr : 0 < r) :
    let tangent := (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2
    let cell := Metric.closedBall tangent r
    IsCompact cell ∧ MeasurableSet cell ∧ cell.Nonempty := by
  dsimp
  refine ⟨isCompact_closedBall _ _, Metric.isClosed_closedBall.measurableSet, ?_⟩
  exact (Metric.nonempty_closedBall).mpr hr.le

end
end VPSP.P2N1FixedSliceTangentCellAtom

#print axioms VPSP.P2N1FixedSliceTangentCellAtom.exists_compact_borel_nonempty_tangentCell
