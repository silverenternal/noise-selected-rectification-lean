import Research.NoiseSelectedRectification.R7FullEscapeQLInterface20260924

/-!
# R7 critical source `q_L`: local analytic facts

This atom records only the finite-parameter positivity and positive-ray
measurability of the scalar equation-(17) transcription.  It deliberately
does not turn the pointwise full-density interface into an integral,
normalization, total-variation, or limiting claim.
-/

namespace VPSP.R7CriticalSourceQLAnalysis20260924

open MeasureTheory Set
open VPSP.R7FullEscapeQLInterface20260924
open VPSP.R7CriticalEscapeHGAlgebra20260924
open VPSP.R7LogTailScalarEquation49Normalizer
noncomputable section

/-- On the source carrier `r > 0`, equation-(17)'s transcribed scalar density
is strictly positive provided its scale and equation-(49) normalizer are
strictly positive. -/
lemma criticalSourceQL_pos
    (L A r : ℝ) (hA : 0 < A) (hr : 0 < r)
    (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2)) :
    0 < criticalSourceQL L A r := by
  unfold criticalSourceQL criticalEscapeH criticalEscapeDsoft
  have hu : 0 < A * r := mul_pos hA hr
  have hbase : 0 < 1 - Real.exp (-(A * r)) := by
    rw [sub_pos]
    exact (Real.exp_lt_one_iff).2 (neg_lt_zero.mpr hu)
  positivity

/-- The `h(A r)` factor is continuous on the strictly positive source ray.
The endpoint is excluded because the displayed `h` expression is singular
there. -/
lemma continuousOn_criticalEscapeH_comp_mul_pos {A : ℝ} (hA : 0 < A) :
    ContinuousOn (fun r : ℝ => criticalEscapeH (A * r)) (Ioi 0) := by
  unfold criticalEscapeH
  apply ContinuousOn.rpow_const
  · exact (continuousOn_const.sub
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id).neg))
  intro r hr
  left
  have hu : 0 < A * r := mul_pos hA hr
  have hbase : 0 < 1 - Real.exp (-(A * r)) := by
    rw [sub_pos]
    exact (Real.exp_lt_one_iff).2 (neg_lt_zero.mpr hu)
  exact ne_of_gt hbase

/-- The scalar source transcription is continuous on the positive ray, hence
AEStronglyMeasurable for the scalar Lebesgue reference restricted to that
ray.  This is not a statement on the Boolean counting-sign reference. -/
lemma continuousOn_criticalSourceQL {L A : ℝ} (hA : 0 < A)
    (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2)) :
    ContinuousOn (criticalSourceQL L A) (Ioi 0) := by
  unfold criticalSourceQL
  have hd : Continuous criticalEscapeDsoft := by
    unfold criticalEscapeDsoft
    apply Continuous.rpow_const
    · fun_prop
    intro x
    left
    positivity
  have hg : Continuous (fun r : ℝ =>
      criticalEscapeG (A * r) - criticalEscapeG A) := by
    unfold criticalEscapeG
    fun_prop
  apply ContinuousOn.div
  · exact (continuousOn_const.mul
      (continuousOn_criticalEscapeH_comp_mul_pos hA)).mul
        (hd.comp hg).continuousOn
  · exact continuousOn_const
  intro r hr
  exact ne_of_gt hK

lemma aestronglyMeasurable_criticalSourceQL_Ioi {L A : ℝ} (hA : 0 < A)
    (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2)) :
    AEStronglyMeasurable (criticalSourceQL L A) (volume.restrict (Ioi 0)) :=
  (continuousOn_criticalSourceQL hA hK).aestronglyMeasurable measurableSet_Ioi

end
end VPSP.R7CriticalSourceQLAnalysis20260924

#print axioms VPSP.R7CriticalSourceQLAnalysis20260924.criticalSourceQL_pos
#print axioms VPSP.R7CriticalSourceQLAnalysis20260924.aestronglyMeasurable_criticalSourceQL_Ioi
