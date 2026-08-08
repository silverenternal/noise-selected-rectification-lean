import Research.NoiseSelectedRectification.TerminalTwoScaleSchedule

/-!
# Variable-exponent Gaussian annuli along the terminal schedule

The radial core-annulus exponent varies with terminal time.  This module
proves the uniform comparison needed to use a fixed Gaussian tail theorem:
if the variable exponent is eventually bounded below by one positive
constant, its annulus tail along `R(epsilon)=epsilon^-1/2` tends to zero.
-/

namespace VPSP.VariableGaussianAnnulusSchedule

open Filter Topology Set MeasureTheory
open VPSP.GaussianFirstMomentAnnulus
open VPSP.TerminalTwoScaleSchedule

noncomputable section

theorem planarGaussianFirstMomentWeight_anti_exponent
    {a0 a A B : ℝ} (ha : a0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ξ : ℝ × ℝ) :
    planarGaussianFirstMomentWeight a A B ξ ≤
      planarGaussianFirstMomentWeight a0 A B ξ := by
  unfold planarGaussianFirstMomentWeight
  apply mul_le_mul_of_nonneg_right _
    (add_nonneg (mul_nonneg hA (norm_nonneg _)) hB)
  rw [Real.exp_le_exp]
  have hr : 0 ≤ VPSP.GaussianRadialTwist.radiusSquared ξ := by
    unfold VPSP.GaussianRadialTwist.radiusSquared
    positivity
  nlinarith

theorem planarGaussianFirstMomentTail_anti_exponent
    {a0 a A B R : ℝ} (ha0 : 0 < a0) (ha : a0 ≤ a)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    planarGaussianFirstMomentTail a A B R ≤
      planarGaussianFirstMomentTail a0 A B R := by
  have haPos : 0 < a := ha0.trans_le ha
  unfold planarGaussianFirstMomentTail
  exact setIntegral_mono_on
    (planarGaussianFirstMomentWeight_integrable haPos hA hB).integrableOn
    (planarGaussianFirstMomentWeight_integrable ha0 hA hB).integrableOn
    (measurableSet_xiBox R).compl
    (fun ξ _ => planarGaussianFirstMomentWeight_anti_exponent ha hA hB ξ)

theorem variableExponentTail_twoScale_tendsto_zero
    {a : ℝ → ℝ} {a0 A B : ℝ}
    (ha0 : 0 < a0) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), a0 ≤ a ε) :
    Tendsto
      (fun ε : ℝ => planarGaussianFirstMomentTail (a ε) A B
        (terminalTwoScaleRadius ε))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [ha] with ε haε
    exact integral_nonneg fun ξ =>
      planarGaussianFirstMomentWeight_nonneg hA hB ξ
  · filter_upwards [ha] with ε haε
    exact planarGaussianFirstMomentTail_anti_exponent ha0 haε hA hB
  · exact planarGaussianFirstMomentTail_twoScale_tendsto_zero ha0 hA hB

end

end VPSP.VariableGaussianAnnulusSchedule

#print axioms VPSP.VariableGaussianAnnulusSchedule.planarGaussianFirstMomentTail_anti_exponent
#print axioms VPSP.VariableGaussianAnnulusSchedule.variableExponentTail_twoScale_tendsto_zero
