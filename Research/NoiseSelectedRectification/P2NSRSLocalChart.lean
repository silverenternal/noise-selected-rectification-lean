import Research.NoiseSelectedRectification.P2NSRSCleanStratumCompatibility
import Research.NoiseSelectedRectification.P1RankSelectedProductChartRegularity

/-!
# Quantitative local original-fibre chart for NSR-S

This N1 node implements `P2_N1_LOCAL_CHART_BLUEPRINT.md`.  It intersects the
actual original-fibre recognition neighbourhood from N0 with the local
determinant neighbourhood derived from the `C¹` rank-selected coordinate.
The output is one shared ball; it is not a pair of unrelated local radii.

No global atlas, measurable frame, Hausdorff coarea formula, tail estimate,
or posterior conclusion is introduced here.
-/

namespace VPSP.P2NSRSLocalChart

open Filter Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedProductCoV
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- A literal NSR-S stratum point has one common positive local window on
which the actual square rank-selected coordinate is defined, has a nonzero
Jacobian bounded away from zero, and recognizes the original target fibre.
The supplied `target_to_ambient` only names the square coordinate convention
required by finite-dimensional COV; it is not stored in the NSR-S skeleton. -/
theorem exists_local_targetFibreC1COVCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      Metric.ball x r ⊆
        (rankSelectedOrthogonalProductChart data.forward (hclean.1.of_le (by norm_num)) x).source ∧
      (∀ z ∈ Metric.ball x r,
        c ≤ |(fderiv ℝ
          (ambientizedRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x target_to_ambient) z).det|) ∧
      ∀ z ∈ Metric.ball x r,
        (data.forward z = data.target ↔
          rankSelectedOrthogonalProductChart data.forward (hclean.1.of_le (by norm_num)) x z ∈
            ({derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)} ×ˢ Set.univ)) := by
  rcases exists_local_original_target_fibre_recognition data hclean alpha hx with
    ⟨u, hu, husource, hrecognition⟩
  rcases exists_pos_radius_det_lower_bound_on_rankSelectedChart data.forward
    (hclean.1.of_le (by norm_num)) x target_to_ambient with
    ⟨r_det, c, hr_det, hc, hdet_source, hdet_lower⟩
  rcases Metric.mem_nhds_iff.mp hu with ⟨r_fibre, hr_fibre, hball_fibre⟩
  let r : ℝ := min r_det r_fibre
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min hr_det hr_fibre
  have hr_det_le : r ≤ r_det := min_le_left _ _
  have hr_fibre_le : r ≤ r_fibre := min_le_right _ _
  refine ⟨r, c, hr, hc, ?_, ?_, ?_⟩
  · intro z hz
    exact hdet_source (Metric.ball_subset_ball hr_det_le hz)
  · intro z hz
    exact hdet_lower z (Metric.ball_subset_ball hr_det_le hz)
  · intro z hz
    exact hrecognition (hball_fibre (Metric.ball_subset_ball hr_fibre_le hz))

/-- The inverse derivative of the literal rank-selected product coordinate
has the correct normal orientation at an NSR-S stratum point: feeding the
true range-selected normal derivative into the inverse returns the same
intrinsic normal vector.  This prevents a later COV step from accidentally
using `J` instead of its reciprocal. -/
theorem inverse_base_derivative_recovers_true_normal
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (_alpha : ι) {x : NSRSAmbient d} (_hx : x ∈ data.stratum _alpha)
    (n : submersionNormalSpace data.forward x) :
    (rankSelectedOrthogonalProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x).symm
        (rankSelectedNormalRestriction data.forward x n, 0) = n ∧
      data.normalGram x =
        normalGramFactor (submersionNormalRestriction data.forward x) := by
  constructor
  · exact rankSelectedOrthogonalProductChart_symm_derivative_apply_normal
      data.forward (hclean.1.of_le (by norm_num)) x n
  · exact normalGram_eq_trueNormalGram data x

end

end VPSP.P2NSRSLocalChart

#print axioms VPSP.P2NSRSLocalChart.exists_local_targetFibreC1COVCell
#print axioms VPSP.P2NSRSLocalChart.inverse_base_derivative_recovers_true_normal
