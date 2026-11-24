import Research.NoiseSelectedRectification.N2GenericRetractionCommonFrameTail20260927
import Research.NoiseSelectedRectification.N2FlatBallOneTimeIncidenceCharge20260927

/-! Instantiate the exact normal small-ball premise of the generic common-frame
tail theorem for the standard one-dimensional Gaussian normal marginal. -/

namespace VPSP.N2GenericStandardGaussianNormalSmallBall20260927

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- An explicit rank-one coefficient for the standard Gaussian normal
marginal: twice its density at zero. -/
def standardGaussianNormalBallCoefficient : ℝ :=
  2 * gaussianPDFReal 0 1 0

theorem standardGaussianNormalBallCoefficient_nonneg :
    0 ≤ standardGaussianNormalBallCoefficient := by
  unfold standardGaussianNormalBallCoefficient
  exact mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 0)

/-- The precise `hnormal` premise required by
`exists_eventual_selected_gaussian_tail_of_source_retraction`, at `q = 1`. -/
theorem standardGaussian_normal_small_ball
    (radius : ℝ) (hradius : 0 < radius) :
    (gaussianReal 0 1) (Metric.ball (0 : ℝ) radius) ≤
      ENNReal.ofReal (standardGaussianNormalBallCoefficient * radius ^ 1) := by
  have hhalf : 0 < radius / 2 := by linarith
  have h :=
    VPSP.N2FlatBallOneTimeIncidenceCharge20260927.standardGaussian_normalBall_le_four_pdf0_t
      (t := radius / 2) hhalf
  have hr : 2 * (radius / 2) = radius := by ring
  rw [hr] at h
  convert h using 1
  congr 1
  unfold standardGaussianNormalBallCoefficient
  ring

end
end VPSP.N2GenericStandardGaussianNormalSmallBall20260927

#print axioms VPSP.N2GenericStandardGaussianNormalSmallBall20260927.standardGaussianNormalBallCoefficient_nonneg
#print axioms VPSP.N2GenericStandardGaussianNormalSmallBall20260927.standardGaussian_normal_small_ball
