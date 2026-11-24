import Research.NoiseSelectedRectification.R7GlobalLogEscapeCOV20260924
import Research.NoiseSelectedRectification.R7ScalarSquareGaussianCoordinate20260923
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Direct R7 logarithmic-window change of variables

A literal local CoV from the positive square-coordinate target to the positive
log coordinate.  The proof uses Mathlib's `lintegral_image...monotoneOn`
Jacobian theorem on the inverse `y ↦ exp (A*y)-1`, so it does not depend on a
finite-away-from-zero square window.
-/
namespace VPSP.R7DirectLogWindowCOV20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7ScalarSquareGaussianCoordinate20260923
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7EscapeBranchJacobian20260924
noncomputable section

noncomputable def scalarEscapeSquareLogDensity (A : ℝ) : ℝ → ENNReal :=
  fun y => ENNReal.ofReal
    (A * Real.exp (A * y) / (2 * Real.sqrt (Real.exp (A * y) - 1)))

lemma measurable_scalarEscapeSquareLogDensity (A : ℝ) :
    Measurable (scalarEscapeSquareLogDensity A) := by
  unfold scalarEscapeSquareLogDensity
  exact (((measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))).div
    (measurable_const.mul
      (measurable_id.sqrt.comp
        ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub measurable_const)))).ennreal_ofReal)

lemma unescapeScalar_strictMono (A : ℝ) (hA : 0 < A) : StrictMono (unescapeScalar A) := by
  intro x y hxy
  unfold unescapeScalar
  exact sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hA)) 1

lemma unescapeScalar_monotoneOn (A : ℝ) (hA : 0 < A) (s : Set ℝ) :
    MonotoneOn (unescapeScalar A) s :=
  (unescapeScalar_strictMono A hA).monotone.monotoneOn s

lemma measurable_escapeScalar (A : ℝ) : Measurable (escapeScalar A) := by
  unfold escapeScalar
  exact (Real.measurable_log.comp (measurable_const.add measurable_id)).div measurable_const

lemma image_unescapeScalar_Ioc (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    unescapeScalar A '' Ioc 0 c = Ioc 0 (unescapeScalar A c) := by
  apply Set.Subset.antisymm
  · rintro z ⟨y, hy, rfl⟩
    exact ⟨unescapeScalar_pos hA hy.1,
      (unescapeScalar_strictMono A hA).monotone hy.2⟩
  · intro z hz
    refine ⟨escapeScalar A z, ?_, ?_⟩
    · have hzpos : 0 < z := hz.1
      have hzc : z ≤ unescapeScalar A c := hz.2
      constructor
      · exact escapeScalar_pos hA hzpos
      · rw [← escapeScalar_unescape A c (ne_of_gt hA)]
        exact ((escapeScalar_strictMonoOn hA).le_iff_le hzpos
          (unescapeScalar_pos hA hc)).mpr hzc
    · exact unescapeScalar_escape A z (ne_of_gt hA) (by linarith [hz.1])

lemma escape_preimage_eq_image_unescape (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (s : Set ℝ) :
    (escapeScalar A) ⁻¹' s ∩ Ioc 0 (unescapeScalar A c) =
      unescapeScalar A '' (s ∩ Ioc 0 c) := by
  ext t
  constructor
  · rintro ⟨hts, ht0, htb⟩
    refine ⟨escapeScalar A t, ⟨hts, ?_⟩, ?_⟩
    · constructor
      · exact escapeScalar_pos hA ht0
      · rw [← escapeScalar_unescape A c (ne_of_gt hA)]
        exact ((escapeScalar_strictMonoOn hA).le_iff_le ht0
          (unescapeScalar_pos hA hc)).mpr htb
    · exact unescapeScalar_escape A t (ne_of_gt hA) (by linarith)
  · rintro ⟨y, ⟨hys, hy0, hyc⟩, rfl⟩
    constructor
    · change escapeScalar A (unescapeScalar A y) ∈ s
      rw [escapeScalar_unescape A y (ne_of_gt hA)]
      exact hys
    · constructor
      · exact unescapeScalar_pos hA hy0
      · exact (unescapeScalar_strictMono A hA).monotone hyc

lemma inverseJacobian_mul_squareDensity (A y : ℝ) (hA : 0 < A) (_hy : 0 < y) :
    ENNReal.ofReal (A * Real.exp (A * y)) *
        ENNReal.ofReal (squareCoordinateJacobian (unescapeScalar A y)) =
      scalarEscapeSquareLogDensity A y := by
  rw [← ENNReal.ofReal_mul (p := A * Real.exp (A * y))
    (q := squareCoordinateJacobian (unescapeScalar A y))
    (mul_nonneg hA.le (Real.exp_pos _).le)]
  rfl

/-- The direct positive-window measure equality.  This is the missing scalar
logarithmic Jacobian bridge; it is not yet the two-tag reference equality. -/
theorem map_escapeScalar_target_Ioc_eq (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    Measure.map (escapeScalar A) (target (Ioc 0 (unescapeScalar A c))) =
      (volume.withDensity (scalarEscapeSquareLogDensity A)).restrict (Ioc 0 c) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_escapeScalar A) hs]
  unfold target
  rw [Measure.restrict_apply (hs.preimage (measurable_escapeScalar A))]
  rw [inter_comm]
  rw [MeasureTheory.withDensity_apply _ (measurableSet_Ioc.inter (hs.preimage (measurable_escapeScalar A)))]
  rw [inter_comm]
  rw [escape_preimage_eq_image_unescape A c hA hc s]
  rw [MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    (f := unescapeScalar A) (f' := fun y => A * Real.exp (A * y))
    (hs.inter measurableSet_Ioc) (fun y _ => (hasDerivAt_unescapeScalar A y).hasDerivWithinAt)
    (unescapeScalar_monotoneOn A hA _)]
  rw [Measure.restrict_apply hs]
  rw [MeasureTheory.withDensity_apply _ (hs.inter measurableSet_Ioc)]
  apply setLIntegral_congr_fun (hs.inter measurableSet_Ioc)
  intro y hy
  change ENNReal.ofReal (A * Real.exp (A * y)) *
    ENNReal.ofReal (squareCoordinateJacobian (unescapeScalar A y)) = _
  rw [inverseJacobian_mul_squareDensity A y hA hy.2.1]

end
end VPSP.R7DirectLogWindowCOV20260924

#print axioms VPSP.R7DirectLogWindowCOV20260924.map_escapeScalar_target_Ioc_eq
