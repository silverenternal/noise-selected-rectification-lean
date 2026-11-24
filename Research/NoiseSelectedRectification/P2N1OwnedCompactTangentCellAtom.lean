import Research.NoiseSelectedRectification.P2NSRSFixedLevelSlice

/-!
# N1 owned compact tangent-cell atom

This packages the domain needed by the fixed-level area node: after shrinking
the owned tangent ball, its closed subball is compact and Borel, remains inside
the literal stratum, and carries the inherited `C¹` regularity.  It does not
state an area formula or a Hausdorff/coarea identity.
-/

namespace VPSP.P2N1OwnedCompactTangentCellAtom

open Set Metric
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSFixedLevelSlice

noncomputable section

theorem exists_owned_compact_tangent_slice_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ ρ : ℝ, 0 < ρ ∧
      IsCompact (closedBall
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 ρ) ∧
      MeasurableSet (closedBall
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 ρ) ∧
      (∀ u ∈ closedBall
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 ρ,
        inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      ContDiffOn ℝ 1 (inverseTangentSlice data hclean x)
        (closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 ρ) := by
  rcases exists_owned_continuousOn_fderiv_inverseTangentSlice_ball
      data hclean howner alpha hx target_to_ambient with
    ⟨r, hr, howned, hc1, hderiv⟩
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hsub : closedBall base ρ ⊆ ball base r := by
    intro u hu
    apply mem_ball.mpr
    exact lt_of_le_of_lt (mem_closedBall.mp hu) (by dsimp [ρ]; linarith)
  refine ⟨ρ, hρ, isCompact_closedBall _ _, Metric.isClosed_closedBall.measurableSet,
    ?_, hc1.mono hsub⟩
  intro u hu
  exact howned u (hsub hu)

end
end VPSP.P2N1OwnedCompactTangentCellAtom

#print axioms VPSP.P2N1OwnedCompactTangentCellAtom.exists_owned_compact_tangent_slice_cell
