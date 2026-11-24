import Research.NoiseSelectedRectification.R7LiteralKernelMeasurability20260923
import Mathlib.Probability.Kernel.CompProdEqIff
namespace VPSP.R7PhysicalSourceBindBridge20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7LiteralWeightedNormalFibreMap20260923
noncomputable section

noncomputable def r7BaseMeasure : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (scalarStandardGaussianDensity x))

local instance r7BaseMeasure_sfinite : SFinite r7BaseMeasure := by
  unfold r7BaseMeasure
  infer_instance

local instance sk (L beta : ℝ) (J : Set ℝ) : IsSFiniteKernel (r7SourceKernel L beta J) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume)
    (r7SourceDensity_ne_top L beta J)

lemma r7_source_bind_eq_compProd (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    (r7BaseMeasure).bind (fun x => Measure.map (Prod.mk x) (r7LiteralSource L beta J x)) =
      (r7BaseMeasure) ⊗ₘ (r7SourceKernel L beta J) := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_r7LiteralSource_tagged' L beta J hJ).aemeasurable]
  rw [Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [r7SourceKernel_apply L beta J hJ x]
  rw [Measure.map_apply measurable_prodMk_left hs]


noncomputable def r7SourceNormalWindow (L beta : ℝ) (J : Set ℝ) : Set (ℝ × ℝ) :=
  Function.uncurry (r7NormalScale L beta) ⁻¹' J

local instance sk_explicit (L beta : ℝ) (J : Set ℝ) :
    IsSFiniteKernel ((Kernel.const ℝ volume).withDensity (r7SourceDensity L beta J)) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume)
    (r7SourceDensity_ne_top L beta J)

lemma r7_compProd_eq_raw_restrict (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    (r7BaseMeasure) ⊗ₘ (r7SourceKernel L beta J) =
      (scalarPhysicalRawMeasure L beta).restrict (r7SourceNormalWindow L beta J) := by
  rw [r7SourceKernel]
  rw [Measure.compProd_withDensity (measurable_r7SourceDensity L beta J hJ)]
  rw [Measure.compProd_const]
  unfold r7BaseMeasure
  rw [prod_withDensity_left (by
    unfold scalarStandardGaussianDensity
    fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (scalarStandardGaussianDensity x)))]
  rw [← withDensity_mul]
  · unfold scalarPhysicalRawMeasure scalarPhysicalReferenceMeasure r7SourceNormalWindow
    rw [restrict_withDensity (hJ.preimage (measurable_r7NormalScale L beta))]
    rw [← withDensity_indicator (hJ.preimage (measurable_r7NormalScale L beta))]
    congr 1
    funext z
    unfold r7SourceDensity scalarPhysicalRawDensity literalFibreWeight
    simp only [Pi.mul_apply]
    by_cases hz : r7NormalScale L beta z.1 z.2 ∈ J
    · have hz' : (z.1, z.2) ∈ Function.uncurry (r7NormalScale L beta) ⁻¹' J := hz
      rw [Set.indicator_of_mem hz']
      have hz'' : z ∈ Function.uncurry (r7NormalScale L beta) ⁻¹' J := hz
      rw [Set.indicator_of_mem hz'']
      rw [← ENNReal.ofReal_mul]
      · congr 1
        ring
      · unfold scalarStandardGaussianDensity
        positivity
    · have hz' : z ∉ Function.uncurry (r7NormalScale L beta) ⁻¹' J := hz
      rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz']
      simp
  · exact ((by
      unfold scalarStandardGaussianDensity
      fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (scalarStandardGaussianDensity x))).comp measurable_fst)
  · exact measurable_r7SourceDensity L beta J hJ

lemma r7_source_bind_eq_raw_restrict (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    (r7BaseMeasure).bind (fun x => Measure.map (Prod.mk x) (r7LiteralSource L beta J x)) =
      (scalarPhysicalRawMeasure L beta).restrict (r7SourceNormalWindow L beta J) := by
  rw [r7_source_bind_eq_compProd L beta J hJ]
  exact r7_compProd_eq_raw_restrict L beta J hJ

/-- Literal physical R7 raw measure, restricted to a Borel normal window,
transports under the exact normal skew map to the rescaled target bind law. -/
theorem map_r7_raw_restrict_normal_skew_eq_target_bind
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Measure.map (fun p : ℝ × ℝ =>
      (p.1, r7NormalScale L beta p.1 p.2))
      ((scalarPhysicalRawMeasure L beta).restrict (r7SourceNormalWindow L beta J)) =
      r7BaseMeasure.bind (fun x => Measure.map (Prod.mk x) (r7LiteralTarget L beta J x)) := by
  rw [← r7_source_bind_eq_raw_restrict L beta J hJ]
  exact map_r7Literal_skew_bind_eq_bind_unconditional L beta J r7BaseMeasure hJ

end
end VPSP.R7PhysicalSourceBindBridge20260923