import Research.NoiseSelectedRectification.R7BranchAwareFixedNormalModel20260923
import Research.NoiseSelectedRectification.R7BranchJointPosteriorCommonMeasure20260923

/-!
# R7 finite two-branch common-measure bridge

A concrete finite reference model joins the branch-aware fixed-normal kernels
with the common-measure posterior algebra.  The reference measure is counting
measure on `Bool` times Lebesgue measure on the normal coordinate space.
The only analytic premise is integrability of the literal joint raw kernel;
it is kept explicit until the Gaussian integrability certificate is registered.
-/

namespace VPSP.R7FiniteTwoBranchCommonMeasureBridge20260923

open MeasureTheory
open VPSP.R7BranchAwareFixedNormalModel20260923
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7BranchJointPosteriorCommonMeasure20260923
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923

noncomputable section

abbrev NormalSpace (q : ℕ) := EuclideanSpace ℝ (Fin q)

/-- The literal finite two-branch common physical reference measure. -/
def twoBranchReferenceMeasure (q : ℕ) : Measure (BranchPhysicalState (NormalSpace q)) :=
  Measure.count.prod volume

/-- The joint raw density is the branch-specific physical normal kernel. -/
def twoBranchRawDensity {q : ℕ} (M : TwoSignFixedNormalModel q) :
    BranchPhysicalState (NormalSpace q) → ℝ :=
  fun z => branchNormalKernel M z.1 z.2

/-- Its normalizer is the sum of the two branch masses. -/
def twoBranchNormalizer {q : ℕ} (M : TwoSignFixedNormalModel q) : ℝ :=
  commonPrecisionNormalizer q M.precision *
    (branchWeight M false + branchWeight M true)

/-- Fubini plus finite counting identifies the joint raw mass with the sum of
its two physical branch integrals. -/
theorem integral_twoBranchRawDensity_eq_sum_branch_integrals
    {q : ℕ} (M : TwoSignFixedNormalModel q)
    (hintegrable : Integrable (twoBranchRawDensity M) (twoBranchReferenceMeasure q)) :
    (∫ z, twoBranchRawDensity M z ∂twoBranchReferenceMeasure q) =
      (∫ y : NormalSpace q, branchNormalKernel M false y) +
      ∫ y : NormalSpace q, branchNormalKernel M true y := by
  rw [twoBranchReferenceMeasure, MeasureTheory.integral_prod _ hintegrable]
  rw [MeasureTheory.integral_count]
  simp [twoBranchRawDensity]
  rw [add_comm]

/-- The concrete joint raw mass equals the common normalizer dictated by the
reciprocal determinants. -/
theorem integral_twoBranchRawDensity_eq_twoBranchNormalizer
    {q : ℕ} (M : TwoSignFixedNormalModel q)
    (hintegrable : Integrable (twoBranchRawDensity M) (twoBranchReferenceMeasure q)) :
    (∫ z, twoBranchRawDensity M z ∂twoBranchReferenceMeasure q) =
      twoBranchNormalizer M := by
  rw [integral_twoBranchRawDensity_eq_sum_branch_integrals M hintegrable,
    integral_branchNormalKernel_eq_commonNormalizer_mul_weight,
    integral_branchNormalKernel_eq_commonNormalizer_mul_weight,
    twoBranchNormalizer]
  ring

/-- The concrete joint normalizer is positive. -/
theorem twoBranchNormalizer_pos {q : ℕ} (M : TwoSignFixedNormalModel q) :
    0 < twoBranchNormalizer M := by
  unfold twoBranchNormalizer
  have hc : 0 < commonPrecisionNormalizer q M.precision := by
    unfold commonPrecisionNormalizer
    exact div_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)
      (pow_pos (Real.sqrt_pos.2 M.precision_pos) _)
  exact mul_pos hc (add_pos (branchWeight_pos M false) (branchWeight_pos M true))

/-- The literal raw density is pointwise positive. -/
theorem twoBranchRawDensity_pos {q : ℕ} (M : TwoSignFixedNormalModel q)
    (z : BranchPhysicalState (NormalSpace q)) : 0 < twoBranchRawDensity M z := by
  unfold twoBranchRawDensity branchNormalKernel affinePrecisionKernel
  exact Real.exp_pos _

/-- The normalized fixed-model density is pointwise nonnegative. -/
theorem normalized_twoBranchRawDensity_nonneg {q : ℕ} (M : TwoSignFixedNormalModel q)
    (z : BranchPhysicalState (NormalSpace q)) :
    0 ≤ physicalPosteriorDensity (twoBranchRawDensity M) (twoBranchNormalizer M) z := by
  exact div_nonneg (le_of_lt (twoBranchRawDensity_pos M z))
    (le_of_lt (twoBranchNormalizer_pos M))

/-- The common-normalizer fixed-model density has unit mass against the
literal finite branch reference measure.  Together with the preceding
pointwise nonnegativity result, this is the fixed-model density-normalization
certificate.  It is not a claim about the nonlinear R7 law. -/
theorem integral_normalized_twoBranchRawDensity_eq_one
    {q : ℕ} (M : TwoSignFixedNormalModel q)
    (hintegrable : Integrable (twoBranchRawDensity M) (twoBranchReferenceMeasure q)) :
    (∫ z, physicalPosteriorDensity (twoBranchRawDensity M)
      (twoBranchNormalizer M) z ∂twoBranchReferenceMeasure q) = 1 := by
  change (∫ z, twoBranchRawDensity M z / twoBranchNormalizer M
    ∂twoBranchReferenceMeasure q) = 1
  rw [MeasureTheory.integral_div,
    integral_twoBranchRawDensity_eq_twoBranchNormalizer M hintegrable]
  exact div_self (ne_of_gt (twoBranchNormalizer_pos M))

/-- Normalizing the literal raw density against its proved finite-branch mass
produces zero density-TV from itself.  This is a concrete common-measure
instantiation, separate from the unresolved nonlinear square/sign transport. -/
theorem physicalDensityTV_twoBranchRaw_self
    {q : ℕ} (M : TwoSignFixedNormalModel q) :
    physicalDensityTV (twoBranchReferenceMeasure q)
      (physicalPosteriorDensity (twoBranchRawDensity M) (twoBranchNormalizer M))
      (physicalCandidateDensity (twoBranchRawDensity M) (twoBranchNormalizer M)) = 0 := by
  unfold physicalDensityTV physicalPosteriorDensity physicalCandidateDensity
    normalizedRawDensity
  simp

end
end VPSP.R7FiniteTwoBranchCommonMeasureBridge20260923

#print axioms VPSP.R7FiniteTwoBranchCommonMeasureBridge20260923.integral_twoBranchRawDensity_eq_sum_branch_integrals
#print axioms VPSP.R7FiniteTwoBranchCommonMeasureBridge20260923.integral_twoBranchRawDensity_eq_twoBranchNormalizer
#print axioms VPSP.R7FiniteTwoBranchCommonMeasureBridge20260923.twoBranchNormalizer_pos
#print axioms VPSP.R7FiniteTwoBranchCommonMeasureBridge20260923.twoBranchRawDensity_pos
#print axioms VPSP.R7FiniteTwoBranchCommonMeasureBridge20260923.normalized_twoBranchRawDensity_nonneg
#print axioms VPSP.R7FiniteTwoBranchCommonMeasureBridge20260923.integral_normalized_twoBranchRawDensity_eq_one
#print axioms VPSP.R7FiniteTwoBranchCommonMeasureBridge20260923.physicalDensityTV_twoBranchRaw_self
