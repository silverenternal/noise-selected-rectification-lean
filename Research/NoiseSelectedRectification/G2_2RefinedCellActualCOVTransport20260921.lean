import Research.NoiseSelectedRectification.G2_2RefinedCellCOVEntry20260921
import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseCOV

/-!
# Actual COV transport for a sufficiently shrunk refined cell

A refined cell already lies in its selected reciprocal-grid source.  If its
Euclidean coordinate image is additionally contained in one C¹ agreement
window of the strict Euclidean local inverse, the original physical cell is
exactly that inverse's image.  The existing Euclidean inverse COV theorem
then gives a genuine change-of-variables formula for integrals on the
*original* cell.  Coordinate-image containment in that agreement window is
kept explicit: current refined allocation only proves source containment.
-/

namespace VPSP.G2_2RefinedCellActualCOVTransport20260921

open MeasureTheory Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseCOV

noncomputable section

/-- A Borel source subcell transports its original-cell integral through the
strict Euclidean inverse once its coordinate image sits inside an explicit
inverse-agreement/C¹ window.  This is the missing mass-transport identity
that the square-COV formula on `chart '' cell` alone does not provide. -/
theorem integralOn_refinedSubcell_eq_euclideanInverseCOV_of_coordinate_window
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d))
    (hcell : MeasurableSet cell)
    (hsource : cell ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source)
    (window : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hwindow : ∀ z ∈ cell,
      euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x z ∈ window)
    (htarget : window ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target)
    (hagree : ∀ q ∈ window,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q)
    (hc1 : ∀ q ∈ window, ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q)
    (g : NSRSAmbient d → ℝ) :
    let chart := euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    (∫ z in cell, g z) =
      ∫ w in e ⁻¹' (chart '' cell),
        |(fderiv ℝ (fun v => Xi (e v)) w).det| * g (Xi (e w)) := by
  dsimp only
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  have hchart_meas : MeasurableSet (chart '' cell) := by
    apply MeasurableSet.image_of_continuousOn_injOn hcell
    · exact chart.continuousOn.mono hsource
    · intro y hy z hz hyz
      exact chart.injOn (hsource hy) (hsource hz) hyz
  have himage : Xi '' (chart '' cell) = cell := by
    apply Subset.antisymm
    · rintro y ⟨q, ⟨z, hz, rfl⟩, rfl⟩
      have hXi : Xi (chart z) = z := by
        change euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x z) = z
        rw [hagree (chart z) (hwindow z hz)]
        exact chart.left_inv (hsource hz)
      rw [hXi]
      exact hz
    · intro z hz
      refine ⟨chart z, ⟨z, hz, rfl⟩, ?_⟩
      change euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x z) = z
      rw [hagree (chart z) (hwindow z hz)]
      exact chart.left_inv (hsource hz)
  have hcov := integralOn_euclideanLocalInverse_image_eq_integralOn_actualDerivative
    data hclean x (chart '' cell) hchart_meas
    (fun q hq => by
      rcases hq with ⟨z, hz, rfl⟩
      exact htarget (hwindow z hz))
    (fun q hq => by
      rcases hq with ⟨z, hz, rfl⟩
      exact hagree (chart z) (hwindow z hz))
    (fun q hq => by
      rcases hq with ⟨z, hz, rfl⟩
      exact hc1 (chart z) (hwindow z hz)) g
  rw [himage] at hcov
  simpa only [chart, Xi, e] using hcov

end
end VPSP.G2_2RefinedCellActualCOVTransport20260921

#print axioms VPSP.G2_2RefinedCellActualCOVTransport20260921.integralOn_refinedSubcell_eq_euclideanInverseCOV_of_coordinate_window
