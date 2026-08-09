import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation
import Research.NoiseSelectedRectification.P2NSRSGlobalPhysicalCover

/-!
# Gaussian suppression on the canonical NSR-S physical complement

The global physical region and its residual barrier are F-side consequences.
This file turns precisely that barrier into the pointwise Gaussian likelihood
estimate shared by every later scalar evidence and bounded observable.  It
does not integrate the estimate: the required normal/Hausdorff coarea bridge
and the resulting common integrable envelope remain separate N1/N2 tasks.
-/

namespace VPSP.P2NSRSCanonicalComplementSuppression

open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGlobalPhysicalCover
open VPSP.P2NSRSNearLevelPhysicalAllocation

noncomputable section

/-- The unnormalised Gaussian residual likelihood used by the NSR-S posterior
at positive noise.  No posterior measure is defined in this module. -/
def residualGaussianLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (epsilon : ℝ) (x : NSRSAmbient d) : ℝ :=
  Real.exp (-(‖data.residual x‖ ^ 2) / (2 * epsilon ^ 2))

/-- The one derived nonescape level exponentially suppresses the genuine
residual likelihood everywhere outside the same canonical physical region.
This is pointwise, so it applies unchanged to the numerator integrand of any
bounded observable and to the scalar evidence integrand. -/
theorem residualGaussianLikelihood_le_outside_canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {x : NSRSAmbient d}
    (hx : x ∉ canonicalPhysicalRegion data hclean howner) :
    residualGaussianLikelihood data epsilon x ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  have henergy := residual_sq_lower_bound_outside_canonicalPhysicalRegion
    data hclean howner hnonescape hx
  have hdenom : 0 < 2 * epsilon ^ 2 := by positivity
  have hquot : Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2) ≤
      ‖data.residual x‖ ^ 2 / (2 * epsilon ^ 2) :=
    (div_le_div_iff_of_pos_right hdenom).2 henergy
  unfold residualGaussianLikelihood
  rw [neg_div]
  exact Real.exp_le_exp.mpr (neg_le_neg hquot)

/-- Auxiliary zero-fibre-allocation counterpart of the complement estimate.
It is retained as a calibration: a cover selected only on the zero fibre does
not by itself cover a residual near-level set.  Integrated NSR-S arguments
must instead use the promoted near-level allocation below. -/
theorem residualGaussianLikelihood_le_outside_globalCanonicalAllocatedRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty)
    (hnonescape : HasGlobalCanonicalAllocatedNonescape data hclean howner hne)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {x : NSRSAmbient d}
    (hx : x ∉ globalCanonicalAllocatedRegion data hclean howner hne) :
    residualGaussianLikelihood data epsilon x ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  have henergy := residual_sq_lower_bound_outside_globalCanonicalAllocatedRegion
    data hclean howner hne hnonescape hx
  have hdenom : 0 < 2 * epsilon ^ 2 := by positivity
  have hquot : Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2) ≤
      ‖data.residual x‖ ^ 2 / (2 * epsilon ^ 2) :=
    (div_le_div_iff_of_pos_right hdenom).2 henergy
  unfold residualGaussianLikelihood
  rw [neg_div]
  exact Real.exp_le_exp.mpr (neg_le_neg hquot)

/-- The promoted N2 complement estimate.  Unlike a zero-fibre-only cover,
this allocation was selected from the full residual near-level set, so its
barrier follows directly from the original F-side nonescape condition. -/
theorem residualGaussianLikelihood_le_outside_nearLevelCanonicalAllocatedRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {x : NSRSAmbient d}
    (hx : x ∉ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne) :
    residualGaussianLikelihood data epsilon x ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  have henergy := residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne hx
  have hdenom : 0 < 2 * epsilon ^ 2 := by positivity
  have hquot : Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2) ≤
      ‖data.residual x‖ ^ 2 / (2 * epsilon ^ 2) :=
    (div_le_div_iff_of_pos_right hdenom).2 henergy
  unfold residualGaussianLikelihood
  rw [neg_div]
  exact Real.exp_le_exp.mpr (neg_le_neg hquot)

end

end VPSP.P2NSRSCanonicalComplementSuppression

#print axioms VPSP.P2NSRSCanonicalComplementSuppression.residualGaussianLikelihood_le_outside_canonicalPhysicalRegion
#print axioms VPSP.P2NSRSCanonicalComplementSuppression.residualGaussianLikelihood_le_outside_globalCanonicalAllocatedRegion
#print axioms VPSP.P2NSRSCanonicalComplementSuppression.residualGaussianLikelihood_le_outside_nearLevelCanonicalAllocatedRegion
