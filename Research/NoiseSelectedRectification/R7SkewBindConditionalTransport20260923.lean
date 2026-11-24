import Research.NoiseSelectedRectification.R7SkewBindTransport20260923
import Research.NoiseSelectedRectification.R7LiteralWeightedNormalFibreFinite20260923

/-! Conditional-source skew transport: the R7 fibre law varies with `x`. -/
namespace VPSP.R7SkewBindConditionalTransport20260923
open MeasureTheory Set
noncomputable section

/-- A skew map transports an already disintegrated source law fibre-by-fibre.
Unlike `map_skew_eq_bind`, the source fibre `S x` may depend on `x`. -/
theorem map_skew_bind_eq_bind {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (g : α → β → γ) (S : α → Measure β) (K : α → Measure γ)
    (hg : Measurable (Function.uncurry g))
    (hS : AEMeasurable (fun x => Measure.map (Prod.mk x) (S x)) μ)
    (hK : AEMeasurable (fun x => Measure.map (Prod.mk x) (K x)) μ)
    (hfibre : ∀ x, Measure.map (g x) (S x) = K x) :
    Measure.map (fun p : α × β => (p.1, g p.1 p.2))
      (μ.bind fun x => Measure.map (Prod.mk x) (S x)) =
      μ.bind fun x => Measure.map (Prod.mk x) (K x) := by
  apply Measure.ext
  intro s hs
  have hskew : Measurable (fun p : α × β => (p.1, g p.1 p.2)) := by
    exact measurable_fst.prodMk hg
  rw [Measure.map_apply hskew hs]
  rw [Measure.bind_apply (hskew hs) hS, Measure.bind_apply hs hK]
  apply lintegral_congr
  intro x
  rw [← hfibre x, Measure.map_map measurable_prodMk_left (hg.of_uncurry_left)]
  rw [Measure.map_apply (measurable_prodMk_left.comp (hg.of_uncurry_left)) hs]
  rw [Measure.map_apply measurable_prodMk_left (hskew hs)]
  rfl
end
end VPSP.R7SkewBindConditionalTransport20260923
#print axioms VPSP.R7SkewBindConditionalTransport20260923.map_skew_bind_eq_bind

namespace VPSP.R7SkewBindConditionalTransport20260923
open MeasureTheory Set
open VPSP.R7LiteralWeightedNormalFibreMap20260923
open VPSP.R7FiniteNormalScaleMap20260923
open VPSP.R7LogTailScalarPhaseFactorization
noncomputable section

def r7NormalScale (L beta : ℝ) (x y : ℝ) : ℝ :=
  normalScaleMap (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y

def r7LiteralSource (L beta : ℝ) (J : Set ℝ) (x : ℝ) : Measure ℝ :=
  weightedSource (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L))
    (literalFibreWeight (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L))) J

def r7LiteralTarget (L beta : ℝ) (J : Set ℝ) (x : ℝ) : Measure ℝ :=
  weightedTarget (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L))
    (literalFibreWeight (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L))) J

lemma measurable_r7NormalScale (L beta : ℝ) : Measurable (Function.uncurry (r7NormalScale L beta)) := by
  unfold r7NormalScale normalScaleMap scalarPolynomialPhaseCoefficient
  fun_prop

lemma map_r7Literal_fibre (L beta : ℝ) (J : Set ℝ) (x : ℝ) (hJ : MeasurableSet J) :
    Measure.map (r7NormalScale L beta x) (r7LiteralSource L beta J x) = r7LiteralTarget L beta J x := by
  exact map_literalFibre_normalScale_eq_target _ _ J (by
    unfold scalarPolynomialPhaseCoefficient; positivity) (Real.exp_pos _) hJ

/-- Finite-window two-dimensional R7 transport, conditional only on the
standard measurable-kernel obligations for the source and target bind families. -/
theorem map_r7Literal_skew_bind_eq_bind (L beta : ℝ) (J : Set ℝ) (μ : Measure ℝ)
    (hJ : MeasurableSet J)
    (hsource_meas : AEMeasurable (fun x => Measure.map (Prod.mk x) (r7LiteralSource L beta J x)) μ)
    (htarget_meas : AEMeasurable (fun x => Measure.map (Prod.mk x) (r7LiteralTarget L beta J x)) μ) :
    Measure.map (fun p : ℝ × ℝ => (p.1, r7NormalScale L beta p.1 p.2))
      (μ.bind fun x => Measure.map (Prod.mk x) (r7LiteralSource L beta J x)) =
      μ.bind fun x => Measure.map (Prod.mk x) (r7LiteralTarget L beta J x) := by
  apply map_skew_bind_eq_bind μ (r7NormalScale L beta) (r7LiteralSource L beta J)
    (r7LiteralTarget L beta J)
  · exact measurable_r7NormalScale L beta
  · exact hsource_meas
  · exact htarget_meas
  · intro x
    exact map_r7Literal_fibre L beta J x hJ
end
end VPSP.R7SkewBindConditionalTransport20260923
#print axioms VPSP.R7SkewBindConditionalTransport20260923.map_r7Literal_skew_bind_eq_bind
