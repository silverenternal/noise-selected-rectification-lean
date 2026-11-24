import Research.NoiseSelectedRectification.R7OpenEndpointWeightedTransportAudit20260924
import Research.NoiseSelectedRectification.R7DirectLogWindowCOV20260924
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# R7 raw square-coordinate origin bridge

A direct one-dimensional Jacobian proof of the previously missing pushforward
on the literal open-at-zero square windows.  It applies the monotone Jacobian
formula to `sqrt` on `Ioc 0 b ∩ s`; hence the integrable singularity is handled
by the theorem itself, without an unproved limiting interchange.
-/
namespace VPSP.R7RawSquareOriginCOV20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ScalarSquareGaussianCoordinate20260923
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7FiniteNegativeBranchMap20260923
open VPSP.R7DirectLogWindowCOV20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7EscapeBranchJacobian20260924
noncomputable section

lemma sqrt_strictMonoOn_Ioi : StrictMonoOn Real.sqrt (Ioi (0 : ℝ)) := by
  apply Real.strictMonoOn_sqrt.mono
  exact fun x hx => (show (0 : ℝ) ≤ x from le_of_lt hx)

lemma image_sqrt_Ioc_inter (b : ℝ) (s : Set ℝ) :
    Real.sqrt '' (Ioc 0 b ∩ s) =
      Ioi (0 : ℝ) ∩ squareMap ⁻¹' (Ioc 0 b ∩ s) := by
  ext x
  constructor
  · rintro ⟨t, ⟨ht, hts⟩, rfl⟩
    constructor
    · exact Real.sqrt_pos.2 ht.1
    · constructor
      · change (Real.sqrt t) ^ 2 ∈ Ioc 0 b
        rw [Real.sq_sqrt ht.1.le]
        exact ht
      · change (Real.sqrt t) ^ 2 ∈ s
        rwa [Real.sq_sqrt ht.1.le]
  · rintro ⟨hx, hsq⟩
    refine ⟨x ^ 2, ?_, ?_⟩
    · constructor
      · exact hsq.1
      · exact hsq.2
    · rw [Real.sqrt_sq_eq_abs, abs_of_pos hx]

lemma map_square_source_Ioc_eq_target_Ioc (b : ℝ) :
    Measure.map squareMap (source (Ioc 0 b)) = target (Ioc 0 b) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_squareMap hs]
  unfold source target
  rw [Measure.restrict_apply (hs.preimage measurable_squareMap)]
  rw [Measure.restrict_apply hs]
  rw [MeasureTheory.withDensity_apply _ (hs.inter measurableSet_Ioc)]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    (f := Real.sqrt) (f' := fun t : ℝ => 1 / (2 * Real.sqrt t))
    (s := Ioc 0 b ∩ s) (u := fun _ : ℝ => (1 : ENNReal))
    (measurableSet_Ioc.inter hs)
    (fun t ht => (Real.hasDerivAt_sqrt (ne_of_gt ht.1.1)).hasDerivWithinAt)
    (sqrt_strictMonoOn_Ioi.monotoneOn.mono (fun x hx => (show 0 < x from hx.1.1)))
  rw [image_sqrt_Ioc_inter] at hcov
  rw [show Ioi (0 : ℝ) ∩ squareMap ⁻¹' (Ioc 0 b ∩ s) =
      (squareMap ⁻¹' s) ∩ (Ioi (0 : ℝ) ∩ squareMap ⁻¹' Ioc 0 b) by
        ext x; simp [and_assoc, and_comm]] at hcov
  rw [MeasureTheory.setLIntegral_one] at hcov
  simpa only [squareCoordinateJacobian, one_div, inter_comm, mul_one] using hcov


lemma image_neg_sqrt_Ioc_inter (b : ℝ) (s : Set ℝ) :
    (fun t : ℝ => -Real.sqrt t) '' (Ioc 0 b ∩ s) =
      Iio (0 : ℝ) ∩ squareMap ⁻¹' (Ioc 0 b ∩ s) := by
  ext x
  constructor
  · rintro ⟨t, ⟨ht, hts⟩, rfl⟩
    constructor
    · exact neg_neg_of_pos (Real.sqrt_pos.2 ht.1)
    · constructor
      · change (-Real.sqrt t) ^ 2 ∈ Ioc 0 b
        rw [neg_sq, Real.sq_sqrt ht.1.le]
        exact ht
      · change (-Real.sqrt t) ^ 2 ∈ s
        rw [neg_sq, Real.sq_sqrt ht.1.le]
        exact hts
  · rintro ⟨hx, hsq⟩
    refine ⟨x ^ 2, ?_, ?_⟩
    · exact ⟨hsq.1, hsq.2⟩
    · change -Real.sqrt (x ^ 2) = x
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (le_of_lt hx), neg_neg]

lemma map_square_sourceNeg_Ioc_eq_target_Ioc (b : ℝ) :
    Measure.map squareMap (sourceNeg (Ioc 0 b)) = target (Ioc 0 b) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_squareMap hs]
  unfold sourceNeg target
  rw [Measure.restrict_apply (hs.preimage measurable_squareMap)]
  rw [Measure.restrict_apply hs]
  rw [MeasureTheory.withDensity_apply _ (hs.inter measurableSet_Ioc)]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
    (f := fun t : ℝ => -Real.sqrt t) (f' := fun t : ℝ => -(1 / (2 * Real.sqrt t)))
    (s := Ioc 0 b ∩ s) (u := fun _ : ℝ => (1 : ENNReal))
    (measurableSet_Ioc.inter hs)
    (fun t ht => (Real.hasDerivAt_sqrt (ne_of_gt ht.1.1)).neg.hasDerivWithinAt)
    ((sqrt_strictMonoOn_Ioi.neg).antitoneOn.mono (fun x hx => (show 0 < x from hx.1.1)))
  rw [image_neg_sqrt_Ioc_inter] at hcov
  rw [show Iio (0 : ℝ) ∩ squareMap ⁻¹' (Ioc 0 b ∩ s) =
      (squareMap ⁻¹' s) ∩ (Iio (0 : ℝ) ∩ squareMap ⁻¹' Ioc 0 b) by
        ext x; simp [and_assoc, and_comm]] at hcov
  rw [MeasureTheory.setLIntegral_one] at hcov
  simpa only [squareCoordinateJacobian, one_div, inter_comm, mul_one, neg_neg] using hcov


/-- Positive raw branch followed by the literal log escape map. -/
theorem map_escapeScalar_map_square_source_Ioc_eq (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    Measure.map (escapeScalar A)
      (Measure.map squareMap (source (Ioc 0 (unescapeScalar A c)))) =
      (volume.withDensity (scalarEscapeSquareLogDensity A)).restrict (Ioc 0 c) := by
  rw [map_square_source_Ioc_eq_target_Ioc]
  exact map_escapeScalar_target_Ioc_eq A c hA hc

/-- The same positive local equality with the two maps mechanically composed. -/
theorem map_escapeScalar_comp_square_source_Ioc_eq (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    Measure.map (escapeScalar A ∘ squareMap)
      (source (Ioc 0 (unescapeScalar A c))) =
      (volume.withDensity (scalarEscapeSquareLogDensity A)).restrict (Ioc 0 c) := by
  rw [← Measure.map_map (measurable_escapeScalar A) measurable_squareMap]
  exact map_escapeScalar_map_square_source_Ioc_eq A c hA hc

/-- Negative raw branch followed by square and literal log escape. -/
theorem map_escapeScalar_comp_square_sourceNeg_Ioc_eq (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    Measure.map (escapeScalar A ∘ squareMap)
      (sourceNeg (Ioc 0 (unescapeScalar A c))) =
      (volume.withDensity (scalarEscapeSquareLogDensity A)).restrict (Ioc 0 c) := by
  rw [← Measure.map_map (measurable_escapeScalar A) measurable_squareMap,
    map_square_sourceNeg_Ioc_eq_target_Ioc]
  exact map_escapeScalar_target_Ioc_eq A c hA hc

end
end VPSP.R7RawSquareOriginCOV20260924

#print axioms VPSP.R7RawSquareOriginCOV20260924.map_square_source_Ioc_eq_target_Ioc
#print axioms VPSP.R7RawSquareOriginCOV20260924.map_square_sourceNeg_Ioc_eq_target_Ioc
#print axioms VPSP.R7RawSquareOriginCOV20260924.map_escapeScalar_comp_square_source_Ioc_eq
#print axioms VPSP.R7RawSquareOriginCOV20260924.map_escapeScalar_comp_square_sourceNeg_Ioc_eq
