import Research.NoiseSelectedRectification.R7IccFinitePositiveBranch20260923

/-!
# Finite negative square-coordinate measure transport

This is the sign-labelled negative counterpart of the finite positive-window
square transport.  It retains the negative source half-line and proves a true
pushforward only on closed square-coordinate windows separated from zero.
-/

namespace VPSP.R7FiniteNegativeBranchMap20260923

open MeasureTheory Set
open VPSP.R7ScalarSquareGaussianCoordinate20260923
open VPSP.R7FullSignSquarePushforward20260923
open VPSP.R7MeasureMapFromIntegrals20260923
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7IccFinitePositiveBranch20260923
noncomputable section

/-- The negative source branch restricted to a square-coordinate window. -/
def sourceNeg (J : Set ℝ) : Measure ℝ :=
  volume.restrict (Iio (0 : ℝ) ∩ squareMap ⁻¹' J)

lemma sourceNeg_indicator_eq (J s : Set ℝ) (hJ : MeasurableSet J) :
    (∫ x, (squareMap ⁻¹' s).indicator (1 : ℝ → ℝ) x ∂sourceNeg J) =
      ∫ x in Iio (0 : ℝ), (J ∩ s).indicator (1 : ℝ → ℝ) (squareMap x) := by
  have hsq : Measurable squareMap := measurable_squareMap
  have hm : MeasurableSet (Iio (0 : ℝ) ∩ squareMap ⁻¹' J) :=
    measurableSet_Iio.inter (hJ.preimage hsq)
  unfold sourceNeg
  rw [← integral_indicator hm]
  rw [← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hi : x ∈ Iio (0 : ℝ)
  · by_cases hj : squareMap x ∈ J
    · by_cases hsx : squareMap x ∈ s <;> simp [Set.indicator, hi, hj, hsx]
    · simp [Set.indicator, hi, hj]
  · simp [Set.indicator, hi]

lemma neg_indicator_transport (J s : Set ℝ) (hJ : MeasurableSet J) :
    (∫ x, (squareMap ⁻¹' s).indicator (1 : ℝ → ℝ) x ∂sourceNeg J) =
      ∫ t, s.indicator (1 : ℝ → ℝ) t ∂target J := by
  rw [sourceNeg_indicator_eq J s hJ, target_indicator_eq J s hJ]
  have h := integral_Iio_squareSign_eq_squareCoordinate
    (fun z : ℝ × ℝ => (J ∩ s).indicator (1 : ℝ → ℝ) z.1)
  simpa [squareMap] using h

/-- The negative square branch transports to the same Jacobian-weighted target
when both window-restricted measures have finite total mass. -/
theorem map_squareNeg_eq_target_of_finite (J : Set ℝ) (hJ : MeasurableSet J)
    (hsource : sourceNeg J Set.univ ≠ (⊤ : ENNReal))
    (htarget : target J Set.univ ≠ (⊤ : ENNReal)) :
    Measure.map squareMap (sourceNeg J) = target J := by
  apply map_eq_of_indicator_integral_eq (sourceNeg J) (target J) squareMap
  · exact measurable_squareMap
  · exact hsource
  · exact htarget
  · intro s hs
    exact neg_indicator_transport J s hJ

lemma sourceNeg_Icc_subset (a b : ℝ) (hb : 0 ≤ b) :
    Iio (0 : ℝ) ∩ squareMap ⁻¹' Icc a b ⊆ Icc (-Real.sqrt b) 0 := by
  intro x hx
  rcases hx with ⟨hxneg, hxa, hxb⟩
  have hpos : -x ∈ Ioi (0 : ℝ) ∩ squareMap ⁻¹' Icc a b := by
    refine ⟨by exact neg_pos.mpr (show x < 0 from hxneg), ?_⟩
    simpa [squareMap] using And.intro hxa hxb
  have hbound := source_Icc_subset a b hb hpos
  constructor
  · linarith [hbound.2]
  · exact le_of_lt hxneg

lemma sourceNeg_Icc_ne_top (a b : ℝ) (hb : 0 ≤ b) :
    sourceNeg (Icc a b) Set.univ ≠ (⊤ : ENNReal) := by
  rw [sourceNeg, Measure.restrict_apply_univ]
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (sourceNeg_Icc_subset a b hb))
  exact isCompact_Icc.measure_lt_top

/-- The negative square map is a genuine pushforward on each closed coordinate
window `Icc a b` with `0 < a ≤ b`. -/
theorem map_squareNeg_source_Icc_eq_target (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareMap (sourceNeg (Icc a b)) = target (Icc a b) := by
  apply map_squareNeg_eq_target_of_finite (Icc a b) measurableSet_Icc
  · exact sourceNeg_Icc_ne_top a b (le_trans (le_of_lt ha) hab)
  · exact target_Icc_ne_top a b ha

end
end VPSP.R7FiniteNegativeBranchMap20260923

#print axioms VPSP.R7FiniteNegativeBranchMap20260923.map_squareNeg_eq_target_of_finite
#print axioms VPSP.R7FiniteNegativeBranchMap20260923.sourceNeg_Icc_ne_top
#print axioms VPSP.R7FiniteNegativeBranchMap20260923.map_squareNeg_source_Icc_eq_target
