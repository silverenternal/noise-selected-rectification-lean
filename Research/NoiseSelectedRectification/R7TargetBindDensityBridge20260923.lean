import Research.NoiseSelectedRectification.R7PhysicalSourceBindBridge20260923
import Research.NoiseSelectedRectification.R7SquareCoordinateDensityFactorization20260923
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# R7 target-bind density bridge

This finite-window atom identifies the target normal-coordinate bind with its
literal product-Lebesgue density and records that density as a function of
`(x^2,u)`.  It does not transport the square coordinate, normalize a measure,
or assert a posterior statement.
-/
namespace VPSP.R7TargetBindDensityBridge20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7PhysicalSourceBindBridge20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7LogTailScalarGaussianNormalizer
noncomputable section

local instance r7BaseMeasure_sfinite : SFinite r7BaseMeasure := by
  unfold r7BaseMeasure
  infer_instance

local instance r7TargetKernel_sfinite (L beta : ℝ) (J : Set ℝ) :
    IsSFiniteKernel (r7TargetKernel L beta J) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume)
    (r7TargetDensity_ne_top L beta J)

/-- The literal product-space density of the finite-window rescaled target
bind, against `volume.prod volume`. -/
noncomputable def r7TargetJointDensity (L beta : ℝ) (J : Set ℝ) (z : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (scalarStandardGaussianDensity z.1) * r7TargetDensity L beta J z.1 z.2

/-- Its square-coordinate presentation. -/
noncomputable def r7TargetJointSquareDensity
    (L beta : ℝ) (J : Set ℝ) (t u : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-t / 2) / Real.sqrt (2 * Real.pi)) *
    r7TargetSquareDensity L beta J t u

lemma measurable_r7TargetJointDensity (L beta : ℝ) (J : Set ℝ)
    (hJ : MeasurableSet J) :
    Measurable (r7TargetJointDensity L beta J) := by
  unfold r7TargetJointDensity
  apply Measurable.mul
  · unfold scalarStandardGaussianDensity
    fun_prop
  · exact measurable_r7TargetDensity L beta J hJ

lemma r7_target_bind_eq_compProd (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    r7BaseMeasure.bind (fun x => Measure.map (Prod.mk x) (r7LiteralTarget L beta J x)) =
      r7BaseMeasure ⊗ₘ r7TargetKernel L beta J := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_r7LiteralTarget_tagged L beta J hJ).aemeasurable]
  rw [Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [r7TargetKernel_apply L beta J hJ x]
  rw [Measure.map_apply measurable_prodMk_left hs]

/-- Exact finite-window identification of the rescaled target bind as a
joint density against product Lebesgue measure. -/
lemma r7_target_bind_eq_withDensity_joint (L beta : ℝ) (J : Set ℝ)
    (hJ : MeasurableSet J) :
    r7BaseMeasure.bind (fun x => Measure.map (Prod.mk x) (r7LiteralTarget L beta J x)) =
      (volume.prod volume).withDensity (r7TargetJointDensity L beta J) := by
  rw [r7_target_bind_eq_compProd L beta J hJ]
  letI : IsSFiniteKernel
      ((Kernel.const ℝ volume).withDensity (r7TargetDensity L beta J)) :=
    Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume)
      (r7TargetDensity_ne_top L beta J)
  rw [r7TargetKernel]
  rw [Measure.compProd_withDensity (measurable_r7TargetDensity L beta J hJ)]
  rw [Measure.compProd_const]
  unfold r7BaseMeasure
  rw [prod_withDensity_left (by
    unfold scalarStandardGaussianDensity
    fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (scalarStandardGaussianDensity x)))]
  rw [← withDensity_mul]
  · rfl
  · exact ((by
      unfold scalarStandardGaussianDensity
      fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (scalarStandardGaussianDensity x))).comp measurable_fst)
  · exact measurable_r7TargetDensity L beta J hJ

/-- Pointwise factorization of the target joint density through `(x^2,u)`. -/
lemma r7TargetJointDensity_eq_squareDensity (L beta : ℝ) (J : Set ℝ) (x u : ℝ) :
    r7TargetJointDensity L beta J (x, u) = r7TargetJointSquareDensity L beta J (x ^ 2) u := by
  unfold r7TargetJointDensity r7TargetJointSquareDensity scalarStandardGaussianDensity
  rw [r7TargetDensity_eq_squareDensity]

lemma measurable_r7TargetJointSquareDensity (L beta : ℝ) (J : Set ℝ)
    (hJ : MeasurableSet J) :
    Measurable (Function.uncurry (r7TargetJointSquareDensity L beta J)) := by
  unfold r7TargetJointSquareDensity
  apply Measurable.mul
  · fun_prop
  · exact measurable_r7TargetSquareDensity L beta J hJ

end
end VPSP.R7TargetBindDensityBridge20260923

#print axioms VPSP.R7TargetBindDensityBridge20260923.r7_target_bind_eq_withDensity_joint
#print axioms VPSP.R7TargetBindDensityBridge20260923.r7TargetJointDensity_eq_squareDensity
