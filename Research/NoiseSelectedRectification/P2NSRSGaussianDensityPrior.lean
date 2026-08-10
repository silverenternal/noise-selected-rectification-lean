import Research.NoiseSelectedRectification.P2NSRSGaussianPriorCompatibility
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The concrete Gaussian-density NSR-S prior

`GaussianPriorCompatibility` is an interface because a posterior theorem may
also use a proved density domination.  This file supplies the literal
Gaussian-density model itself, separately exposing its sole remaining
normalisation obligation.  Thus later work cannot silently replace the
finite-dimensional integral of the displayed density by an arbitrary
probability-prior assumption.
-/

namespace VPSP.P2NSRSGaussianDensityPrior

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

/-- The literal ambient Gaussian-density prior with a named real constant.
It is a measure before, and independently of, the proof that a chosen
constant normalizes it in a given finite dimension. -/
def gaussianDensityPrior
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (normalizingConstant : ℝ) :
    Measure (NSRSAmbient d) :=
  volume.withDensity (fun x => ENNReal.ofReal
    (normalizingConstant * data.gaussianWeight x))

/-- The finite-dimensional standard-Gaussian normalizing constant in the
project's `exp (-‖x‖² / 2)` convention. -/
def standardGaussianNormalizingConstant (d : ℕ) : ℝ :=
  ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹

theorem standardGaussianNormalizingConstant_pos (d : ℕ) :
    0 < standardGaussianNormalizingConstant d := by
  unfold standardGaussianNormalizingConstant
  positivity

/-- The ambient Gaussian weight integrates to its finite-dimensional
normalizing mass.  This is Mathlib's Gaussian Fourier integral, specialized
to the exact NSR-S Euclidean ambient convention. -/
theorem integral_gaussianWeight
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    (∫ x : NSRSAmbient d, data.gaussianWeight x) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := NSRSAmbient d) (by norm_num : 0 < (1 / 2 : ℝ))
  convert h using 1
  · congr 1
    funext x
    unfold NSRSFibreSkeleton.gaussianWeight
    congr 1
    ring
  · rw [finrank_euclideanSpace]
    norm_num
    field_simp [Real.pi_ne_zero]

/-- Integrability of the literal NSR-S ambient Gaussian weight.  It is
derived from the complex Gaussian integrability theorem rather than inferred
from the value of a real integral. -/
theorem integrable_gaussianWeight
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    Integrable data.gaussianWeight := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := NSRSAmbient d) (b := (1 / 2 : ℂ)) (by norm_num) 0 0
  have hnorm := h.norm
  convert hnorm using 1
  ext x
  unfold NSRSFibreSkeleton.gaussianWeight
  simp [Complex.norm_exp, Complex.mul_re, Complex.neg_re, ← Complex.ofReal_pow]
  ring

/-- The literal standard-Gaussian density has unit total mass in every finite
dimension.  This discharges the normalisation premise of the concrete prior;
no external probability instance is assumed. -/
theorem standardGaussianDensityPrior_univ
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    gaussianDensityPrior data (standardGaussianNormalizingConstant d) Set.univ = 1 := by
  let c := standardGaussianNormalizingConstant d
  let Z := (2 * Real.pi) ^ ((d : ℝ) / 2)
  have hZpos : 0 < Z := by
    dsimp [Z]
    positivity
  have hweight_nonneg : ∀ x : NSRSAmbient d, 0 ≤ data.gaussianWeight x := by
    intro x
    unfold NSRSFibreSkeleton.gaussianWeight
    exact Real.exp_nonneg _
  have hintegrable : Integrable (fun x : NSRSAmbient d => c * data.gaussianWeight x) := by
    exact (integrable_gaussianWeight data).const_mul c
  have hnonneg : 0 ≤ᵐ[volume] (fun x : NSRSAmbient d => c * data.gaussianWeight x) := by
    filter_upwards with x
    exact mul_nonneg (standardGaussianNormalizingConstant_pos d).le (hweight_nonneg x)
  have hintegral : (∫ x : NSRSAmbient d, c * data.gaussianWeight x) = 1 := by
    rw [integral_const_mul, integral_gaussianWeight data]
    change Z⁻¹ * Z = 1
    exact inv_mul_cancel₀ hZpos.ne'
  unfold gaussianDensityPrior
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintegrable hnonneg,
    hintegral]
  norm_num

/-- The concrete density prior immediately satisfies the exact compatibility
interface as soon as its constant is positive.  This is an equality of
measures, not a normalisation claim. -/
def gaussianDensityPriorCompatibility
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (normalizingConstant : ℝ)
    (hconstant : 0 < normalizingConstant) :
    GaussianPriorCompatibility data (gaussianDensityPrior data normalizingConstant) :=
  ⟨normalizingConstant, hconstant, rfl⟩

/-- The finite-dimensional Gaussian integral is the only remaining condition
for the concrete density prior to be a probability measure.  Keeping it as
an explicit equality makes a future normalisation proof visible to the final
NSR-S theorem rather than hiding it behind an instance. -/
theorem gaussianDensityPrior_isProbability_of_univ
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (normalizingConstant : ℝ)
    (hmass : gaussianDensityPrior data normalizingConstant Set.univ = 1) :
    IsProbabilityMeasure (gaussianDensityPrior data normalizingConstant) :=
  ⟨hmass⟩

/-- The NSR-S standard Gaussian prior is an actual probability measure, with
both its density and its normalising constant proved in Lean. -/
theorem standardGaussianDensityPrior_isProbability
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    IsProbabilityMeasure (gaussianDensityPrior data (standardGaussianNormalizingConstant d)) :=
  gaussianDensityPrior_isProbability_of_univ data _
    (standardGaussianDensityPrior_univ data)

/-- The standard Gaussian prior supplies the exact N2 compatibility premise
without any additional density assumption. -/
def standardGaussianDensityPriorCompatibility
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    GaussianPriorCompatibility data
      (gaussianDensityPrior data (standardGaussianNormalizingConstant d)) :=
  gaussianDensityPriorCompatibility data _ (standardGaussianNormalizingConstant_pos d)

end

end VPSP.P2NSRSGaussianDensityPrior

#print axioms VPSP.P2NSRSGaussianDensityPrior.gaussianDensityPriorCompatibility
#print axioms VPSP.P2NSRSGaussianDensityPrior.gaussianDensityPrior_isProbability_of_univ
#print axioms VPSP.P2NSRSGaussianDensityPrior.standardGaussianDensityPrior_univ
#print axioms VPSP.P2NSRSGaussianDensityPrior.standardGaussianDensityPrior_isProbability
