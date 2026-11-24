import Research.NoiseSelectedRectification.R7FiniteTaggedSquareMap20260923

/-!
# Finite square-coordinate transport with measurable weights

Weights that factor through the square coordinate can be transported through
the certified finite-window square pushforwards.
-/
namespace VPSP.R7FiniteWeightedSquareTransport20260923
open MeasureTheory Set
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7IccFinitePositiveBranch20260923
open VPSP.R7FiniteNegativeBranchMap20260923
open VPSP.R7FiniteTaggedSquareMap20260923
noncomputable section

/-- Density transport along an already established measurable pushforward. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (w : β → ENNReal)
    (hf : Measurable f) (hw : Measurable w) :
    Measure.map f (μ.withDensity (fun x => w (f x))) = (Measure.map f μ).withDensity w := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hs.preimage hf)]
  rw [withDensity_apply w hs, ← lintegral_indicator hs w]
  rw [← lintegral_indicator (hs.preimage hf) (fun x => w (f x))]
  rw [lintegral_map (hw.indicator hs) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s <;> simp [Set.indicator, hx]

def weightedSource (J : Set ℝ) (w : ℝ → ENNReal) : Measure ℝ :=
  (source J).withDensity (fun x => w (squareMap x))
def weightedSourceNeg (J : Set ℝ) (w : ℝ → ENNReal) : Measure ℝ :=
  (sourceNeg J).withDensity (fun x => w (squareMap x))
def weightedTarget (J : Set ℝ) (w : ℝ → ENNReal) : Measure ℝ :=
  (target J).withDensity w

theorem map_square_weightedSource_Icc (w : ℝ → ENNReal) (hw : Measurable w)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareMap (weightedSource (Icc a b) w) = weightedTarget (Icc a b) w := by
  unfold weightedSource weightedTarget
  rw [map_withDensity_comp (source (Icc a b)) squareMap w measurable_squareMap hw,
    map_square_source_Icc_eq_target a b ha hab]

theorem map_square_weightedSourceNeg_Icc (w : ℝ → ENNReal) (hw : Measurable w)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareMap (weightedSourceNeg (Icc a b) w) = weightedTarget (Icc a b) w := by
  unfold weightedSourceNeg weightedTarget
  rw [map_withDensity_comp (sourceNeg (Icc a b)) squareMap w measurable_squareMap hw,
    map_squareNeg_source_Icc_eq_target a b ha hab]
end
end VPSP.R7FiniteWeightedSquareTransport20260923

#print axioms VPSP.R7FiniteWeightedSquareTransport20260923.map_withDensity_comp
#print axioms VPSP.R7FiniteWeightedSquareTransport20260923.map_square_weightedSource_Icc
#print axioms VPSP.R7FiniteWeightedSquareTransport20260923.map_square_weightedSourceNeg_Icc
