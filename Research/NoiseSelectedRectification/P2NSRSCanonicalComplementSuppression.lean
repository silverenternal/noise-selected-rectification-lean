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

/-- At every fixed noise value, the literal likelihood is continuous whenever
the declared residual is continuous.  This is deliberately stronger than the
measurability used by the global posterior: it is the compact-cell input for
the fixed-slice area and Fubini route, so local integrability is never inferred
from a totalised set integral.  Positivity of `epsilon` is not needed here:
division by a fixed real scalar is continuous in Lean's total field, while
small-noise asymptotics impose positivity separately. -/
theorem continuous_residualGaussianLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (epsilon : ℝ) :
    Continuous (residualGaussianLikelihood data epsilon) := by
  unfold residualGaussianLikelihood NSRSFibreSkeleton.residual
  exact (((hclean.1.continuous.sub continuous_const).norm.pow 2).neg.div_const _).rexp

/-- The likelihood is Borel on the literal ambient space.  The local
change-of-variables modules use this named statement rather than rebuilding a
measurability proof from an untracked residual expression. -/
theorem measurable_residualGaussianLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (epsilon : ℝ) :
    Measurable (residualGaussianLikelihood data epsilon) :=
  (continuous_residualGaussianLikelihood data hclean epsilon).measurable

/-- At positive noise the literal likelihood is bounded by one.  This bound
is only a fixed-noise local-integrability fact; it is not the uniform normal
envelope needed for N2's rescaled, countable-cell limit. -/
theorem residualGaussianLikelihood_nonneg_le_one
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (x : NSRSAmbient d) :
    0 ≤ residualGaussianLikelihood data epsilon x ∧
      residualGaussianLikelihood data epsilon x ≤ 1 := by
  constructor
  · exact Real.exp_nonneg _
  · have hdenom : 0 < 2 * epsilon ^ 2 := by positivity
    have hquotient : 0 ≤ ‖data.residual x‖ ^ 2 / (2 * epsilon ^ 2) :=
      div_nonneg (sq_nonneg _) hdenom.le
    unfold residualGaussianLikelihood
    rw [neg_div]
    rw [show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hquotient)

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
#print axioms VPSP.P2NSRSCanonicalComplementSuppression.continuous_residualGaussianLikelihood
#print axioms VPSP.P2NSRSCanonicalComplementSuppression.measurable_residualGaussianLikelihood
#print axioms VPSP.P2NSRSCanonicalComplementSuppression.residualGaussianLikelihood_nonneg_le_one
