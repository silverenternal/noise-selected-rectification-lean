import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseNumerator
import Research.NoiseSelectedRectification.GaussianRadialTwistProbability
import Mathlib.MeasureTheory.Group.Integral

/-!
# Exact midpoint cancellation of the full posterior numerator

At observation zero, the actual positive-noise posterior numerator integrand
is odd in the complete Gaussian source coordinate.  The standard planar
Gaussian is invariant under coordinatewise negation, so its full Bochner
integral vanishes.  No core restriction or outside-branch deletion is used.
-/

namespace VPSP.RadialTwistMidpointOddNumeratorCancellation

open MeasureTheory ProbabilityTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator

noncomputable section

private theorem radiusSquared_neg (x : ℝ × ℝ) :
    radiusSquared (-x) = radiusSquared x := by
  simp [radiusSquared]

/-- The actual nonlinear affine radial twist is odd. -/
theorem affineRadialTwist_neg (κ : ℝ) (x : ℝ × ℝ) :
    affineRadialTwist κ (-x) = -affineRadialTwist κ x := by
  unfold affineRadialTwist radialTwist
  rw [radiusSquared_neg]
  unfold rotate
  ext <;> simp <;> ring

/-- The complete OU-contracted interpolation centre is odd in the source. -/
theorem ouContractedInterpolation_neg (κ c t : ℝ) (x : ℝ × ℝ) :
    ouContractedInterpolation κ c t (-x) =
      -ouContractedInterpolation κ c t x := by
  unfold ouContractedInterpolation
  rw [affineRadialTwist_neg]
  module

/-- At observation zero, reflecting the kernel centre does not change the
actual additive Gaussian likelihood. -/
theorem additiveGaussianKernelReal_neg_center_zero (v : ℝ) (m : ℝ × ℝ) :
    additiveGaussianKernelReal v (-m) (0 : ℝ × ℝ) =
      additiveGaussianKernelReal v m (0 : ℝ × ℝ) := by
  unfold additiveGaussianKernelReal radiusSquared
  simp

/-- The full source integrand is odd at observation zero.  This statement is
about the actual posterior integrand, before any source-domain split. -/
theorem posteriorNumeratorIntegrand_zero_neg
    (κ c t : ℝ) (x : ℝ × ℝ) :
    posteriorNumeratorIntegrand κ c t (0 : ℝ × ℝ) (-x) =
      -posteriorNumeratorIntegrand κ c t (0 : ℝ × ℝ) x := by
  unfold posteriorNumeratorIntegrand
  rw [ouContractedInterpolation_neg, affineRadialTwist_neg,
    additiveGaussianKernelReal_neg_center_zero]
  module

/-- The standard planar Gaussian is preserved by simultaneous negation of
both coordinates.  This is derived from the real Gaussian map theorem and
the exact product representation of the named project measure. -/
theorem standardGaussianMeasure_measurePreserving_neg :
    MeasurePreserving (fun x : ℝ × ℝ => -x)
      standardGaussianMeasure standardGaussianMeasure := by
  have hrealMap :
      Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hreal : MeasurePreserving (fun x : ℝ => -x)
      (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, hrealMap⟩
  have hprod := hreal.prod hreal
  rw [standardGaussianMeasure_eq_prod]
  have hfun :
      (Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)) =
        (fun x : ℝ × ℝ => -x) := by
    funext x
    rfl
  rw [← hfun]
  exact hprod

/-- Integral invariance of the actual full integrand under source negation. -/
theorem integral_posteriorNumeratorIntegrand_zero_comp_neg
    {κ c t : ℝ} :
    (∫ x, posteriorNumeratorIntegrand κ c t (0 : ℝ × ℝ) (-x)
        ∂standardGaussianMeasure) =
      ∫ x, posteriorNumeratorIntegrand κ c t (0 : ℝ × ℝ) x
        ∂standardGaussianMeasure := by
  have hpres := standardGaussianMeasure_measurePreserving_neg
  have hpresEquiv :
      MeasurePreserving (MeasurableEquiv.neg (ℝ × ℝ))
        standardGaussianMeasure standardGaussianMeasure := by
    simpa using hpres
  have hcomp := hpresEquiv.integral_comp'
    (posteriorNumeratorIntegrand κ c t (0 : ℝ × ℝ))
  simpa using hcomp

/-- The actual full posterior numerator is exactly zero at observation zero.
The physical assumptions ensure that the source integrand is genuinely
Bochner integrable; no cancellation of undefined integrals is used. -/
theorem posteriorNumerator_zero
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    posteriorNumerator κ c t (0 : ℝ × ℝ) = 0 := by
  let f : (ℝ × ℝ) → (ℝ × ℝ) :=
    posteriorNumeratorIntegrand κ c t (0 : ℝ × ℝ)
  have hf : Integrable f standardGaussianMeasure :=
    posteriorNumeratorIntegrand_integrable hc ht (0 : ℝ × ℝ)
  have hfneg : Integrable (fun x => f (-x)) standardGaussianMeasure := by
    have hcomp :=
      standardGaussianMeasure_measurePreserving_neg.integrable_comp_of_integrable hf
    simpa [Function.comp_def] using hcomp
  have hinvariant : (∫ x, f (-x) ∂standardGaussianMeasure) =
      ∫ x, f x ∂standardGaussianMeasure := by
    exact integral_posteriorNumeratorIntegrand_zero_comp_neg
  have hpairIntegral :
      (∫ x, f x + f (-x) ∂standardGaussianMeasure) = 0 := by
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun x => by
      change f x + f (-x) = 0
      rw [show f (-x) = -f x by
        simpa [f] using posteriorNumeratorIntegrand_zero_neg κ c t x]
      exact add_neg_cancel (f x)
  have hsum : (∫ x, f x ∂standardGaussianMeasure) +
      ∫ x, f x ∂standardGaussianMeasure = 0 := by
    calc
      (∫ x, f x ∂standardGaussianMeasure) +
          ∫ x, f x ∂standardGaussianMeasure =
          (∫ x, f x ∂standardGaussianMeasure) +
            ∫ x, f (-x) ∂standardGaussianMeasure := by rw [hinvariant]
      _ = ∫ x, f x + f (-x) ∂standardGaussianMeasure :=
        (integral_add hf hfneg).symm
      _ = 0 := hpairIntegral
  have htwo : (2 : ℝ) • (∫ x, f x ∂standardGaussianMeasure) = 0 := by
    simpa only [two_smul ℝ] using hsum
  have hzero : (∫ x, f x ∂standardGaussianMeasure) = 0 := by
    rcases smul_eq_zero.mp htwo with htwoZero | hresult
    · norm_num at htwoZero
    · exact hresult
  simpa [posteriorNumerator, f] using hzero

/-- R0-B1 at the midpoint: the full core-plus-outside numerator vanishes for
every positive refresh level. -/
theorem midpoint_posteriorNumerator_zero
    {κ c : ℝ} (hc : 0 < c) :
    posteriorNumerator κ c (1 / 2 : ℝ) (0 : ℝ × ℝ) = 0 := by
  exact posteriorNumerator_zero hc (by norm_num)

end

end VPSP.RadialTwistMidpointOddNumeratorCancellation

#print axioms VPSP.RadialTwistMidpointOddNumeratorCancellation.affineRadialTwist_neg
#print axioms VPSP.RadialTwistMidpointOddNumeratorCancellation.ouContractedInterpolation_neg
#print axioms VPSP.RadialTwistMidpointOddNumeratorCancellation.posteriorNumeratorIntegrand_zero_neg
#print axioms VPSP.RadialTwistMidpointOddNumeratorCancellation.standardGaussianMeasure_measurePreserving_neg
#print axioms VPSP.RadialTwistMidpointOddNumeratorCancellation.integral_posteriorNumeratorIntegrand_zero_comp_neg
#print axioms VPSP.RadialTwistMidpointOddNumeratorCancellation.posteriorNumerator_zero
#print axioms VPSP.RadialTwistMidpointOddNumeratorCancellation.midpoint_posteriorNumerator_zero
