import Research.NoiseSelectedRectification.R7FiniteWeightedNormalScaleMap20260923

/-! Literal R7 specialization of the finite weighted normal-fibre COV. -/
namespace VPSP.R7LiteralWeightedNormalFibreMap20260923
open MeasureTheory Set
open scoped ENNReal
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7FiniteNormalScaleMap20260923
noncomputable section

def literalFibreWeight (a eps : ℝ) (y : ℝ) : ℝ :=
  scalarStandardGaussianDensity y * scalarLogTailFibreLikelihood a eps y

lemma measurable_literalFibreWeight (a eps : ℝ) : Measurable (literalFibreWeight a eps) := by
  unfold literalFibreWeight scalarStandardGaussianDensity scalarLogTailFibreLikelihood
  fun_prop

lemma literalFibreWeight_nonneg (a eps y : ℝ) : 0 ≤ literalFibreWeight a eps y := by
  unfold literalFibreWeight scalarStandardGaussianDensity scalarLogTailFibreLikelihood
  positivity

/-- The literal Gaussian-likelihood R7 fibre has the weighted `ENNReal`
pushforward formula on every measurable window once its two finite window
masses are supplied. -/
theorem map_literalFibre_normalScale_eq_target_of_finite (a eps : ℝ) (J : Set ℝ)
    (ha : 0 < a) (heps : 0 < eps) (hJ : MeasurableSet J)
    (hsource : weightedSource a eps (literalFibreWeight a eps) J Set.univ ≠ (⊤ : ENNReal))
    (htarget : weightedTarget a eps (literalFibreWeight a eps) J Set.univ ≠ (⊤ : ENNReal)) :
    Measure.map (normalScaleMap a eps) (weightedSource a eps (literalFibreWeight a eps) J) =
      weightedTarget a eps (literalFibreWeight a eps) J := by
  apply map_weighted_normalScale_eq_target_of_finite a eps (literalFibreWeight a eps) J
    ha heps (measurable_literalFibreWeight a eps) (literalFibreWeight_nonneg a eps) hJ hsource htarget
end
end VPSP.R7LiteralWeightedNormalFibreMap20260923
#print axioms VPSP.R7LiteralWeightedNormalFibreMap20260923.map_literalFibre_normalScale_eq_target_of_finite
