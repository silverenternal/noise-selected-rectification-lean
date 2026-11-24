import Research.NoiseSelectedRectification.R7FiniteNegativeBranchMap20260923

/-!
# Finite tagged two-branch square transport

This combines the already finite positive and negative square-coordinate
transport results while retaining their distinct real sign tags.
-/
namespace VPSP.R7FiniteTaggedSquareMap20260923
open MeasureTheory Set
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7IccFinitePositiveBranch20260923
open VPSP.R7FiniteNegativeBranchMap20260923
noncomputable section

def tagPos (t : ℝ) : ℝ × ℝ := (t, 1)
def tagNeg (t : ℝ) : ℝ × ℝ := (t, -1)
def squareSignMap (x : ℝ) : ℝ × ℝ := (squareMap x, Real.sign x)

lemma measurable_tagPos : Measurable tagPos := measurable_id.prodMk measurable_const
lemma measurable_tagNeg : Measurable tagNeg := measurable_id.prodMk measurable_const
lemma measurable_squareSignMap : Measurable squareSignMap :=
  measurable_squareMap.prodMk VPSP.R7SquareSignJointLawTransport20260923.measurable_real_sign

lemma ae_pos_branch (a b : ℝ) :
    (∀ᵐ x ∂source (Icc a b), squareSignMap x = (tagPos ∘ squareMap) x) := by
  apply Filter.Eventually.mono
    (ae_restrict_mem (measurableSet_Ioi.inter (measurableSet_Icc.preimage measurable_squareMap)))
  intro x hx
  simp [squareSignMap, tagPos, Real.sign_of_pos hx.1]

lemma ae_neg_branch (a b : ℝ) :
    (∀ᵐ x ∂sourceNeg (Icc a b), squareSignMap x = (tagNeg ∘ squareMap) x) := by
  apply Filter.Eventually.mono
    (ae_restrict_mem (measurableSet_Iio.inter (measurableSet_Icc.preimage measurable_squareMap)))
  intro x hx
  simp [squareSignMap, tagNeg, Real.sign_of_neg hx.1]

theorem map_squareSign_source_Icc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignMap (source (Icc a b)) =
      Measure.map tagPos (target (Icc a b)) := by
  calc
    Measure.map squareSignMap (source (Icc a b)) =
        Measure.map (tagPos ∘ squareMap) (source (Icc a b)) :=
      Measure.map_congr (ae_pos_branch a b)
    _ = Measure.map tagPos (Measure.map squareMap (source (Icc a b))) :=
      (Measure.map_map measurable_tagPos measurable_squareMap).symm
    _ = Measure.map tagPos (target (Icc a b)) := by
      rw [map_square_source_Icc_eq_target a b ha hab]

theorem map_squareSign_sourceNeg_Icc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignMap (sourceNeg (Icc a b)) =
      Measure.map tagNeg (target (Icc a b)) := by
  calc
    Measure.map squareSignMap (sourceNeg (Icc a b)) =
        Measure.map (tagNeg ∘ squareMap) (sourceNeg (Icc a b)) :=
      Measure.map_congr (ae_neg_branch a b)
    _ = Measure.map tagNeg (Measure.map squareMap (sourceNeg (Icc a b))) :=
      (Measure.map_map measurable_tagNeg measurable_squareMap).symm
    _ = Measure.map tagNeg (target (Icc a b)) := by
      rw [map_squareNeg_source_Icc_eq_target a b ha hab]

theorem map_squareSign_twoBranch_source_Icc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignMap (source (Icc a b) + sourceNeg (Icc a b)) =
      Measure.map tagPos (target (Icc a b)) + Measure.map tagNeg (target (Icc a b)) := by
  rw [Measure.map_add _ _ measurable_squareSignMap,
    map_squareSign_source_Icc a b ha hab,
    map_squareSign_sourceNeg_Icc a b ha hab]
end
end VPSP.R7FiniteTaggedSquareMap20260923

#print axioms VPSP.R7FiniteTaggedSquareMap20260923.map_squareSign_source_Icc
#print axioms VPSP.R7FiniteTaggedSquareMap20260923.map_squareSign_sourceNeg_Icc
#print axioms VPSP.R7FiniteTaggedSquareMap20260923.map_squareSign_twoBranch_source_Icc
