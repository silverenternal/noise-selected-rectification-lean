import Research.NoiseSelectedRectification.R7SelectedRootConditionalCandidateTV20260923

/-!
# R7 selected-root densities on the literal common physical reference

This module gives the full posterior and the separately normalized selected
head candidate as densities on the same literal `(x,y)` product-Lebesgue
reference.  It deliberately stops before evaluating their absolute difference:
that last calculation must use the head/complement partition and preserve the
head-specific normalization.
-/

namespace VPSP.R7SelectedRootCommonReferenceDensity20260923

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7PhysicalNormalizerPhaseBridge20260918
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootConditionalCandidateTV20260923
noncomputable section

/-- The real density of the separately normalized literal selected head with
respect to `scalarPhysicalReferenceMeasure`. -/
def r7SelectedRootPhysicalCandidateDensity
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) (z : ℝ × ℝ) : ℝ := by
  classical
  exact if z ∈ r7SelectedRootPhysicalHead T n then
    scalarPhysicalRawDensity L beta z /
      (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal
  else 0

lemma measurable_r7SelectedRootPhysicalCandidateDensity
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measurable (r7SelectedRootPhysicalCandidateDensity L beta T n) := by
  unfold r7SelectedRootPhysicalCandidateDensity
  exact (measurable_scalarPhysicalRawDensity L beta).div measurable_const |>.ite
    (measurableSet_r7SelectedRootPhysicalHead T n) measurable_const

/-- On a positive literal head, the candidate has the stated common-reference
Lebesgue density. -/
theorem r7SelectedRootPhysicalCandidateMeasure_eq_withDensity
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    r7SelectedRootPhysicalCandidateMeasure L beta T n =
      scalarPhysicalReferenceMeasure.withDensity
        (fun z => ENNReal.ofReal (r7SelectedRootPhysicalCandidateDensity L beta T n z)) := by
  rw [r7SelectedRootPhysicalCandidateMeasure,
    r7SelectedRootPhysicalRawHeadMeasure_eq_withDensity]
  let m := r7SelectedRootPhysicalRawHeadMass L beta T n
  have hm_top : m ≠ ∞ := ne_of_lt (r7SelectedRootPhysicalRawHeadMass_lt_top L beta T n)
  have hm_real : 0 < m.toReal := ENNReal.toReal_pos (ne_of_gt hmass) hm_top
  have hm_ofReal : ENNReal.ofReal m.toReal = m := ENNReal.ofReal_toReal hm_top
  rw [← MeasureTheory.withDensity_smul _
    (measurable_r7SelectedRootPhysicalHeadDensity L beta T n).ennreal_ofReal]
  congr 1
  funext z
  classical
  by_cases hz : z ∈ r7SelectedRootPhysicalHead T n
  · simp only [Pi.smul_apply, smul_eq_mul, r7SelectedRootPhysicalCandidateDensity, hz,
      if_pos, r7SelectedRootPhysicalHeadDensity]
    rw [ENNReal.ofReal_div_of_pos hm_real, ENNReal.div_eq_inv_mul, hm_ofReal]
  · simp [r7SelectedRootPhysicalCandidateDensity, r7SelectedRootPhysicalHeadDensity, hz]

/-- The selected raw head is contained in the full raw physical law, hence
its normalizing mass never exceeds the global physical normalizer.  This is
the sign inequality needed when the common-reference absolute difference is
split over the head and its complement. -/
theorem r7SelectedRootPhysicalRawHeadMass_le_globalNormalizer
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    r7SelectedRootPhysicalRawHeadMass L beta T n ≤
      ENNReal.ofReal (scalarPhysicalIteratedNormalizer L beta) := by
  have hraw : scalarPhysicalRawMeasure L beta Set.univ =
      ENNReal.ofReal (scalarPhysicalIteratedNormalizer L beta) := by
    unfold scalarPhysicalRawMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_scalarPhysicalRawDensity L beta)
      (ae_of_all _ fun z => (scalarPhysicalRawDensity_pos L beta z).le)]
    exact congrArg ENNReal.ofReal (integral_scalarPhysicalRawDensity_eq_iterated L beta)
  unfold r7SelectedRootPhysicalRawHeadMass
  rw [← hraw]
  exact measure_mono (subset_univ _)

/-- Real form of the preceding raw-head/global-normalizer comparison. -/
theorem r7SelectedRootPhysicalRawHeadMass_toReal_le_globalNormalizer
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal ≤
      scalarPhysicalIteratedNormalizer L beta := by
  rw [← ENNReal.toReal_ofReal (scalarPhysicalIteratedNormalizer_pos L beta).le]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  exact r7SelectedRootPhysicalRawHeadMass_le_globalNormalizer L beta T n

/-- The full physical posterior is definitionally the normalized raw density
on the same product-Lebesgue reference. -/
theorem scalarPhysicalPosteriorMeasure_eq_withDensity
    (L beta : ℝ) :
    scalarPhysicalPosteriorMeasure L beta =
      scalarPhysicalReferenceMeasure.withDensity
        (fun z => ENNReal.ofReal (scalarPhysicalPosteriorDensity L beta z)) := by
  rfl

end
end VPSP.R7SelectedRootCommonReferenceDensity20260923

#print axioms VPSP.R7SelectedRootCommonReferenceDensity20260923.measurable_r7SelectedRootPhysicalCandidateDensity
#print axioms VPSP.R7SelectedRootCommonReferenceDensity20260923.r7SelectedRootPhysicalCandidateMeasure_eq_withDensity
#print axioms VPSP.R7SelectedRootCommonReferenceDensity20260923.r7SelectedRootPhysicalRawHeadMass_le_globalNormalizer
#print axioms VPSP.R7SelectedRootCommonReferenceDensity20260923.r7SelectedRootPhysicalRawHeadMass_toReal_le_globalNormalizer
#print axioms VPSP.R7SelectedRootCommonReferenceDensity20260923.scalarPhysicalPosteriorMeasure_eq_withDensity
