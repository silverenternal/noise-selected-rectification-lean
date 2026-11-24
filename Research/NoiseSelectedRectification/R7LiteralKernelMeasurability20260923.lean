import Research.NoiseSelectedRectification.R7SkewBindConditionalTransport20260923
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.MapComap
namespace VPSP.R7SkewBindConditionalTransport20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7LiteralWeightedNormalFibreMap20260923
open VPSP.R7FiniteNormalScaleMap20260923
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7LiteralWeightedNormalFibreMap20260923
open VPSP.R7FiniteNormalScaleMap20260923
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7LogTailScalarGaussianNormalizer
noncomputable section

def r7SourceDensity (L beta : ℝ) (J : Set ℝ) (x y : ℝ) : ENNReal :=
  (Function.uncurry (r7NormalScale L beta) ⁻¹' J).indicator
    (fun p : ℝ × ℝ => ENNReal.ofReal (literalFibreWeight
      (scalarPolynomialPhaseCoefficient beta p.1) (Real.exp (-L)) p.2)) (x, y)

def r7SourceKernel (L beta : ℝ) (J : Set ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume) (r7SourceDensity L beta J)

lemma measurable_r7SourceDensity (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Measurable (Function.uncurry (r7SourceDensity L beta J)) := by
  unfold r7SourceDensity
  apply Measurable.indicator
  · unfold literalFibreWeight scalarStandardGaussianDensity scalarLogTailFibreLikelihood
      scalarPolynomialPhaseCoefficient
    fun_prop
  · exact hJ.preimage (measurable_r7NormalScale L beta)

lemma r7SourceKernel_apply (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (x : ℝ) :
    r7SourceKernel L beta J x = r7LiteralSource L beta J x := by
  rw [r7SourceKernel, Kernel.withDensity_apply _ (measurable_r7SourceDensity L beta J hJ)]
  unfold r7LiteralSource weightedSource r7SourceDensity
  have hpre : MeasurableSet (normalScaleMap (scalarPolynomialPhaseCoefficient beta x)
      (Real.exp (-L)) ⁻¹' J) := hJ.preimage (measurable_normalScaleMap _ _)
  rw [restrict_withDensity hpre, ← withDensity_indicator hpre]
  congr 1
end
end VPSP.R7SkewBindConditionalTransport20260923

namespace VPSP.R7SkewBindConditionalTransport20260923
open ProbabilityTheory MeasureTheory

lemma r7SourceDensity_ne_top (L beta : ℝ) (J : Set ℝ) (x y : ℝ) :
    r7SourceDensity L beta J x y ≠ (⊤ : ENNReal) := by
  unfold r7SourceDensity
  by_cases h : r7NormalScale L beta x y ∈ J <;> simp [h, ENNReal.ofReal_ne_top]

local instance r7SourceKernel_isSFinite (L beta : ℝ) (J : Set ℝ) :
    IsSFiniteKernel (r7SourceKernel L beta J) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume)
    (r7SourceDensity_ne_top L beta J)

noncomputable def r7TaggedSourceKernel (L beta : ℝ) (J : Set ℝ) : Kernel ℝ (ℝ × ℝ) :=
  Kernel.map
    (Kernel.compProd (r7SourceKernel L beta J)
      (Kernel.deterministic (fun p : ℝ × ℝ => p.1) (by fun_prop)))
    Prod.swap

lemma r7TaggedSourceKernel_apply (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (x : ℝ) :
    r7TaggedSourceKernel L beta J x = MeasureTheory.Measure.map (Prod.mk x) (r7LiteralSource L beta J x) := by
  rw [r7TaggedSourceKernel, Kernel.map_apply _ measurable_swap]
  ext s hs
  rw [Measure.map_apply measurable_swap hs]
  rw [Kernel.compProd_deterministic_apply (by fun_prop) (measurable_swap hs)
    (r7SourceKernel L beta J) x]
  rw [Measure.map_apply measurable_prodMk_left hs]
  rw [r7SourceKernel_apply L beta J hJ x]
  rfl

lemma measurable_r7LiteralSource_tagged' (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Measurable (fun x => MeasureTheory.Measure.map (Prod.mk x) (r7LiteralSource L beta J x)) := by
  rw [show (fun x => MeasureTheory.Measure.map (Prod.mk x) (r7LiteralSource L beta J x)) =
    r7TaggedSourceKernel L beta J by
      funext x
      exact (r7TaggedSourceKernel_apply L beta J hJ x).symm]
  exact (r7TaggedSourceKernel L beta J).measurable
end VPSP.R7SkewBindConditionalTransport20260923

namespace VPSP.R7SkewBindConditionalTransport20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7LiteralWeightedNormalFibreMap20260923
open VPSP.R7FiniteNormalScaleMap20260923
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7LogTailScalarGaussianNormalizer

noncomputable def r7TargetDensity (L beta : ℝ) (J : Set ℝ) (x u : ℝ) : ENNReal :=
  J.indicator (fun _ => ENNReal.ofReal
    ((Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x) *
      literalFibreWeight (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L))
        (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x * u))) u

noncomputable def r7TargetKernel (L beta : ℝ) (J : Set ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume) (r7TargetDensity L beta J)

lemma measurable_r7TargetDensity (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Measurable (Function.uncurry (r7TargetDensity L beta J)) := by
  unfold r7TargetDensity
  apply Measurable.indicator
  · unfold literalFibreWeight scalarStandardGaussianDensity scalarLogTailFibreLikelihood
      scalarPolynomialPhaseCoefficient
    fun_prop
  · exact hJ.preimage measurable_snd

lemma r7TargetDensity_ne_top (L beta : ℝ) (J : Set ℝ) (x u : ℝ) :
    r7TargetDensity L beta J x u ≠ (⊤ : ENNReal) := by
  unfold r7TargetDensity
  by_cases h : u ∈ J <;> simp [h, ENNReal.ofReal_ne_top]

local instance r7TargetKernel_isSFinite (L beta : ℝ) (J : Set ℝ) :
    IsSFiniteKernel (r7TargetKernel L beta J) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume)
    (r7TargetDensity_ne_top L beta J)

lemma r7TargetKernel_apply (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (x : ℝ) :
    r7TargetKernel L beta J x = r7LiteralTarget L beta J x := by
  rw [r7TargetKernel, Kernel.withDensity_apply _ (measurable_r7TargetDensity L beta J hJ)]
  rw [Kernel.const_apply]
  unfold r7LiteralTarget weightedTarget r7TargetDensity
  rw [restrict_withDensity hJ, ← withDensity_indicator hJ]
  congr 1

noncomputable def r7TaggedTargetKernel (L beta : ℝ) (J : Set ℝ) : Kernel ℝ (ℝ × ℝ) :=
  Kernel.map
    (Kernel.compProd (r7TargetKernel L beta J)
      (Kernel.deterministic (fun p : ℝ × ℝ => p.1) (by fun_prop)))
    Prod.swap

lemma r7TaggedTargetKernel_apply (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (x : ℝ) :
    r7TaggedTargetKernel L beta J x = Measure.map (Prod.mk x) (r7LiteralTarget L beta J x) := by
  rw [r7TaggedTargetKernel, Kernel.map_apply _ measurable_swap]
  ext s hs
  rw [Measure.map_apply measurable_swap hs]
  rw [Kernel.compProd_deterministic_apply (by fun_prop) (measurable_swap hs)
    (r7TargetKernel L beta J) x]
  rw [Measure.map_apply measurable_prodMk_left hs]
  rw [r7TargetKernel_apply L beta J hJ x]
  rfl

lemma measurable_r7LiteralTarget_tagged (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Measurable (fun x => Measure.map (Prod.mk x) (r7LiteralTarget L beta J x)) := by
  rw [show (fun x => Measure.map (Prod.mk x) (r7LiteralTarget L beta J x)) =
    r7TaggedTargetKernel L beta J by
      funext x
      exact (r7TaggedTargetKernel_apply L beta J hJ x).symm]
  exact (r7TaggedTargetKernel L beta J).measurable

end VPSP.R7SkewBindConditionalTransport20260923

namespace VPSP.R7SkewBindConditionalTransport20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

/-- The literal R7 finite-window skew transport has no remaining
measure-valued-kernel measurability hypotheses. -/
theorem map_r7Literal_skew_bind_eq_bind_unconditional (L beta : ℝ) (J : Set ℝ)
    (μ : Measure ℝ) (hJ : MeasurableSet J) :
    Measure.map (fun p : ℝ × ℝ => (p.1, r7NormalScale L beta p.1 p.2))
      (μ.bind fun x => Measure.map (Prod.mk x) (r7LiteralSource L beta J x)) =
      μ.bind fun x => Measure.map (Prod.mk x) (r7LiteralTarget L beta J x) := by
  apply map_r7Literal_skew_bind_eq_bind L beta J μ hJ
  · exact (measurable_r7LiteralSource_tagged' L beta J hJ).aemeasurable
  · exact (measurable_r7LiteralTarget_tagged L beta J hJ).aemeasurable

end VPSP.R7SkewBindConditionalTransport20260923
#print axioms VPSP.R7SkewBindConditionalTransport20260923.map_r7Literal_skew_bind_eq_bind_unconditional

namespace VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7LogTailScalarPhaseFactorization

/-- The scalar R7 normal coefficient depends only on the square coordinate. -/
lemma scalarPolynomialPhaseCoefficient_neg (beta x : ℝ) :
    scalarPolynomialPhaseCoefficient beta (-x) = scalarPolynomialPhaseCoefficient beta x := by
  unfold scalarPolynomialPhaseCoefficient
  ring_nf

end VPSP.R7SkewBindConditionalTransport20260923

namespace VPSP.R7SkewBindConditionalTransport20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7LogTailScalarPhaseFactorization

/-- The literal rescaled R7 target density is even in its square-coordinate
preimage variable. -/
lemma r7TargetDensity_neg (L beta : ℝ) (J : Set ℝ) (x u : ℝ) :
    r7TargetDensity L beta J (-x) u = r7TargetDensity L beta J x u := by
  unfold r7TargetDensity
  rw [show scalarPolynomialPhaseCoefficient beta (-x) = scalarPolynomialPhaseCoefficient beta x by
    unfold scalarPolynomialPhaseCoefficient
    ring_nf]

end VPSP.R7SkewBindConditionalTransport20260923
namespace VPSP.R7SkewBindConditionalTransport20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7LiteralWeightedNormalFibreMap20260923
open VPSP.R7FiniteNormalScaleMap20260923
open VPSP.R7LogTailScalarPhaseFactorization
lemma r7SourceDensity_neg2 (L beta : ℝ) (J : Set ℝ) (x y : ℝ) :
    r7SourceDensity L beta J (-x) y = r7SourceDensity L beta J x y := by
  have hc : scalarPolynomialPhaseCoefficient beta (-x) = scalarPolynomialPhaseCoefficient beta x := by
    unfold scalarPolynomialPhaseCoefficient
    ring_nf
  have hm : r7NormalScale L beta (-x) y = r7NormalScale L beta x y := by
    unfold r7NormalScale normalScaleMap
    rw [hc]
  have hw : literalFibreWeight (scalarPolynomialPhaseCoefficient beta (-x)) (Real.exp (-L)) y =
      literalFibreWeight (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y := by rw [hc]
  unfold r7SourceDensity
  by_cases h : r7NormalScale L beta x y ∈ J
  · have hn : r7NormalScale L beta (-x) y ∈ J := by rwa [hm]
    simp [h, hn, hw]
  · have hn : r7NormalScale L beta (-x) y ∉ J := by rwa [hm]
    simp [h, hn]
end VPSP.R7SkewBindConditionalTransport20260923
