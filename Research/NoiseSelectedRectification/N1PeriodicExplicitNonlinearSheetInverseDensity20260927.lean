import Research.NoiseSelectedRectification.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927

/-!
Explicit inverse and density factors for the nonlinear periodic sheet chart
`H(x,y) = (y(y-1), x)` on `|y| < 1/2`.  Its image is the fixed rectangle
`(-1/4, 3/4) × ℝ`. These are statements about the explicit replacement
chart; no equality with the original canonical chart image is asserted.
-/

namespace VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927

open Set MeasureTheory
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.N2PeriodicSharpSheetSelectedBudget20260927
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility

noncomputable section

def nonlinearSheetImage : Set (ℝ × ℝ) :=
  Set.Ioo (-(1 / 4 : ℝ)) (3 / 4) ×ˢ Set.univ

def nonlinearSheetInverse (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2, (1 - Real.sqrt (1 + 4 * w.1)) / 2)

theorem nonlinearSheetInverse_mem_source
    {w : ℝ × ℝ} (hw : w ∈ nonlinearSheetImage) :
    nonlinearSheetInverse w ∈ nonlinearSheetSource := by
  have hq : -(1 / 4 : ℝ) < w.1 ∧ w.1 < 3 / 4 := hw.1
  have hrad : 0 < 1 + 4 * w.1 := by linarith
  have hrootpos : 0 < Real.sqrt (1 + 4 * w.1) := Real.sqrt_pos.2 hrad
  have hrootsq : (Real.sqrt (1 + 4 * w.1)) ^ 2 = 1 + 4 * w.1 :=
    Real.sq_sqrt hrad.le
  have hrootlt : Real.sqrt (1 + 4 * w.1) < 2 := by nlinarith
  change |(1 - Real.sqrt (1 + 4 * w.1)) / 2| < 1 / 2
  apply abs_lt.mpr
  constructor <;> linarith

theorem nonlinearSheetChart_leftInverse_on_image
    {w : ℝ × ℝ} (hw : w ∈ nonlinearSheetImage) :
    nonlinearSheetChart (nonlinearSheetInverse w) = w := by
  have hq : -(1 / 4 : ℝ) < w.1 := hw.1.1
  have hrad : 0 ≤ 1 + 4 * w.1 := by linarith
  have hrootsq : (Real.sqrt (1 + 4 * w.1)) ^ 2 = 1 + 4 * w.1 :=
    Real.sq_sqrt hrad
  apply Prod.ext
  · dsimp [nonlinearSheetChart, nonlinearSheetInverse]
    nlinarith
  · rfl

theorem nonlinearSheetChart_mem_image
    {z : ℝ × ℝ} (hz : z ∈ nonlinearSheetSource) :
    nonlinearSheetChart z ∈ nonlinearSheetImage := by
  have hy : -(1 / 2 : ℝ) < z.2 ∧ z.2 < 1 / 2 := abs_lt.mp hz
  change z.2 * (z.2 - 1) ∈ Set.Ioo (-(1 / 4 : ℝ)) (3 / 4) ∧ z.1 ∈ Set.univ
  constructor
  · constructor <;> nlinarith [sq_nonneg (z.2 - 1 / 2)]
  · trivial

theorem nonlinearSheetInverse_rightInverse_on_source
    {z : ℝ × ℝ} (hz : z ∈ nonlinearSheetSource) :
    nonlinearSheetInverse (nonlinearSheetChart z) = z := by
  have hleft := nonlinearSheetChart_leftInverse_on_image
    (nonlinearSheetChart_mem_image hz)
  exact nonlinearSheetChart_injOn
    (nonlinearSheetInverse_mem_source (nonlinearSheetChart_mem_image hz))
    hz hleft

theorem nonlinearSheetChart_image_source_eq :
    nonlinearSheetChart '' nonlinearSheetSource = nonlinearSheetImage := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact nonlinearSheetChart_mem_image hz
  · intro hw
    exact ⟨nonlinearSheetInverse w, nonlinearSheetInverse_mem_source hw,
      nonlinearSheetChart_leftInverse_on_image hw⟩

/-- The inverse normal-height formula makes the forward absolute Jacobian
exactly the positive square root of the image discriminant. -/
theorem nonlinearSheet_forward_absJacobian_at_inverse
    {w : ℝ × ℝ} (hw : w ∈ nonlinearSheetImage) :
    |(fderiv ℝ nonlinearSheetChart (nonlinearSheetInverse w)).det| =
      Real.sqrt (1 + 4 * w.1) := by
  rw [nonlinearSheetChart_abs_det_eq _ (nonlinearSheetInverse_mem_source hw)]
  dsimp [nonlinearSheetInverse]
  ring

theorem nonlinearSheet_discriminant_sqrt_pos
    {w : ℝ × ℝ} (hw : w ∈ nonlinearSheetImage) :
    0 < Real.sqrt (1 + 4 * w.1) := by
  apply Real.sqrt_pos.2
  have hq : -(1 / 4 : ℝ) < w.1 := hw.1.1
  linarith

/-- The precise image-side inverse Jacobian density. -/
def nonlinearSheetInverseJacobian (w : ℝ × ℝ) : ℝ :=
  1 / Real.sqrt (1 + 4 * w.1)

theorem nonlinearSheetInverseJacobian_eq_recip_forward
    {w : ℝ × ℝ} (hw : w ∈ nonlinearSheetImage) :
    nonlinearSheetInverseJacobian w =
      1 / |(fderiv ℝ nonlinearSheetChart (nonlinearSheetInverse w)).det| := by
  rw [nonlinearSheet_forward_absJacobian_at_inverse hw]
  rfl

/-- The real Gaussian prior in the explicit nonlinear coordinates. -/
def nonlinearSheetCoordinatePrior (w : ℝ × ℝ) : ℝ :=
  periodicGaussianPrior (nonlinearSheetInverse w) *
    nonlinearSheetInverseJacobian w

/-- Dropping the nonnegative normal-height square bounds the physical
Gaussian prior by the tangent Gaussian, with the exact inverse Jacobian
retained. This bound is pointwise and does not yet integrate a noise tail. -/
theorem nonlinearSheetCoordinatePrior_le_tangentGaussian_over_sqrt
    (w : ℝ × ℝ) :
    nonlinearSheetCoordinatePrior w ≤
      Real.exp (-(w.2 ^ 2) / 2) /
        Real.sqrt (1 + 4 * w.1) := by
  have hnormal : 0 ≤ (nonlinearSheetInverse w).2 ^ 2 := sq_nonneg _
  have hprior : periodicGaussianPrior (nonlinearSheetInverse w) ≤
      Real.exp (-(w.2 ^ 2) / 2) := by
    unfold periodicGaussianPrior nonlinearSheetInverse
    apply Real.exp_le_exp.mpr
    dsimp
    nlinarith
  have hJ : 0 ≤ nonlinearSheetInverseJacobian w := by
    unfold nonlinearSheetInverseJacobian
    positivity
  calc
    nonlinearSheetCoordinatePrior w =
        periodicGaussianPrior (nonlinearSheetInverse w) *
          nonlinearSheetInverseJacobian w := rfl
    _ ≤ Real.exp (-(w.2 ^ 2) / 2) *
          nonlinearSheetInverseJacobian w :=
        mul_le_mul_of_nonneg_right hprior hJ
    _ = _ := by rw [nonlinearSheetInverseJacobian]; ring

def nonlinearSheetCoordinatePosteriorDensity (epsilon : ℝ) (w : ℝ × ℝ) : ℝ :=
  periodicPosteriorDensity epsilon (nonlinearSheetInverse w) *
    nonlinearSheetInverseJacobian w

/-- The image normal coordinate is the exact second residual component.
The first residual component can only increase the Gaussian energy. -/
theorem periodicMixedEnergy_inverse_ge_normal_square
    {w : ℝ × ℝ} (hw : w ∈ nonlinearSheetImage) :
    w.1 ^ 2 ≤ periodicMixedEnergy (nonlinearSheetInverse w) := by
  have hq : (nonlinearSheetInverse w).2 *
      ((nonlinearSheetInverse w).2 - 1) = w.1 := by
    have h := congrArg Prod.fst (nonlinearSheetChart_leftInverse_on_image hw)
    simpa only [nonlinearSheetChart] using h
  rw [periodicMixedEnergy, periodicMixedForward]
  rw [hq]
  nlinarith [sq_nonneg
    ((nonlinearSheetInverse w).2 *
      Real.sin (Real.pi * (nonlinearSheetInverse w).1))]

theorem nonlinearSheetCoordinatePosterior_le_gaussian_normal_envelope
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {w : ℝ × ℝ} (hw : w ∈ nonlinearSheetImage) :
    nonlinearSheetCoordinatePosteriorDensity epsilon w ≤
      Real.exp (-(w.2 ^ 2) / 2) *
        Real.exp (-(w.1 ^ 2) / (2 * epsilon ^ 2)) /
          Real.sqrt (1 + 4 * w.1) := by
  have hlike : periodicAmbientLikelihood epsilon (nonlinearSheetInverse w) ≤
      Real.exp (-(w.1 ^ 2) / (2 * epsilon ^ 2)) := by
    unfold periodicAmbientLikelihood
    apply Real.exp_le_exp.mpr
    have henergy := periodicMixedEnergy_inverse_ge_normal_square hw
    have hden : 0 < 2 * epsilon ^ 2 := by positivity
    apply (div_le_div_iff₀ hden hden).mpr
    nlinarith
  have hlike_nonneg : 0 ≤ periodicAmbientLikelihood epsilon
      (nonlinearSheetInverse w) := Real.exp_nonneg _
  have hprior_nonneg : 0 ≤ periodicGaussianPrior (nonlinearSheetInverse w) :=
    periodicGaussianPrior_nonneg _
  have hJ_nonneg : 0 ≤ nonlinearSheetInverseJacobian w := by
    unfold nonlinearSheetInverseJacobian
    positivity
  have hprior := nonlinearSheetCoordinatePrior_le_tangentGaussian_over_sqrt w
  calc
    nonlinearSheetCoordinatePosteriorDensity epsilon w =
        nonlinearSheetCoordinatePrior w *
          periodicAmbientLikelihood epsilon (nonlinearSheetInverse w) := by
        unfold nonlinearSheetCoordinatePosteriorDensity nonlinearSheetCoordinatePrior
          periodicPosteriorDensity
        ring
    _ ≤ (Real.exp (-(w.2 ^ 2) / 2) /
          Real.sqrt (1 + 4 * w.1)) *
          periodicAmbientLikelihood epsilon (nonlinearSheetInverse w) :=
        mul_le_mul_of_nonneg_right hprior hlike_nonneg
    _ ≤ (Real.exp (-(w.2 ^ 2) / 2) /
          Real.sqrt (1 + 4 * w.1)) *
          Real.exp (-(w.1 ^ 2) / (2 * epsilon ^ 2)) := by
        apply mul_le_mul_of_nonneg_left hlike
        positivity
    _ = _ := by ring

/-- Away from the nonlinear chart's lower image endpoint, the inverse
Jacobian is uniformly at most two. This is the usable Gaussian envelope on
the safe normal window `q ≥ -3/16`. -/
theorem nonlinearSheetInverseJacobian_le_two_of_safe_normal
    {w : ℝ × ℝ} (hw : w ∈ nonlinearSheetImage)
    (hsafe : -(3 / 16 : ℝ) ≤ w.1) :
    nonlinearSheetInverseJacobian w ≤ 2 := by
  have hrad : 0 ≤ 1 + 4 * w.1 := by
    have hq := hw.1.1
    linarith
  have hrootnonneg := Real.sqrt_nonneg (1 + 4 * w.1)
  have hrootsq := Real.sq_sqrt hrad
  have hrootbound : 1 / 2 ≤ Real.sqrt (1 + 4 * w.1) := by
    nlinarith
  have hrootpos : 0 < Real.sqrt (1 + 4 * w.1) := by linarith
  unfold nonlinearSheetInverseJacobian
  apply (div_le_iff₀ hrootpos).mpr
  linarith

theorem nonlinearSheetCoordinatePosterior_safe_gaussian_envelope
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {w : ℝ × ℝ} (hw : w ∈ nonlinearSheetImage)
    (hsafe : -(3 / 16 : ℝ) ≤ w.1) :
    nonlinearSheetCoordinatePosteriorDensity epsilon w ≤
      2 * Real.exp (-(w.2 ^ 2) / 2) *
        Real.exp (-(w.1 ^ 2) / (2 * epsilon ^ 2)) := by
  have hfirst := nonlinearSheetCoordinatePosterior_le_gaussian_normal_envelope
    hepsilon hw
  have hJ := nonlinearSheetInverseJacobian_le_two_of_safe_normal hw hsafe
  rw [show Real.exp (-(w.2 ^ 2) / 2) *
      Real.exp (-(w.1 ^ 2) / (2 * epsilon ^ 2)) /
      Real.sqrt (1 + 4 * w.1) =
      (Real.exp (-(w.2 ^ 2) / 2) *
        Real.exp (-(w.1 ^ 2) / (2 * epsilon ^ 2))) *
        nonlinearSheetInverseJacobian w by
        unfold nonlinearSheetInverseJacobian
        ring] at hfirst
  calc
    nonlinearSheetCoordinatePosteriorDensity epsilon w ≤
        (Real.exp (-(w.2 ^ 2) / 2) *
          Real.exp (-(w.1 ^ 2) / (2 * epsilon ^ 2))) *
          nonlinearSheetInverseJacobian w := hfirst
    _ ≤ (Real.exp (-(w.2 ^ 2) / 2) *
          Real.exp (-(w.1 ^ 2) / (2 * epsilon ^ 2))) * 2 := by
        apply mul_le_mul_of_nonneg_left hJ
        positivity
    _ = _ := by ring

theorem nonlinearSheetCoordinatePosterior_pullback
    (epsilon : ℝ) {z : ℝ × ℝ} (hz : z ∈ nonlinearSheetSource) :
    (1 - 2 * z.2) *
      nonlinearSheetCoordinatePosteriorDensity epsilon (nonlinearSheetChart z) =
        periodicPosteriorDensity epsilon z := by
  have hw := nonlinearSheetChart_mem_image hz
  have hinv := nonlinearSheetInverse_rightInverse_on_source hz
  have hJ : nonlinearSheetInverseJacobian (nonlinearSheetChart z) =
      1 / (1 - 2 * z.2) := by
    rw [nonlinearSheetInverseJacobian_eq_recip_forward hw, hinv,
      nonlinearSheetChart_abs_det_eq z hz]
  have hpos : 0 < 1 - 2 * z.2 := by
    change |z.2| < 1 / 2 at hz
    have hupper := (abs_lt.mp hz).2
    linarith
  unfold nonlinearSheetCoordinatePosteriorDensity
  rw [hinv, hJ]
  field_simp

/-- Exact finite-noise density transport over an *original* disjointified
selected sheet cell. The image and inverse are those of the explicit new
chart; the source integral keeps the original allocation and posterior
density. No ε-asymptotic budget is used or claimed. -/
theorem originalSelectedSheetCell_posterior_integral_eq_nonlinearImage
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) (epsilon : ℝ) :
    (∫ z in periodicSelectedSheetCell hnonescape hne n,
      periodicPosteriorDensity epsilon z) =
      ∫ w in nonlinearSheetChart ''
        originalSelectedOpenSheetCell hnonescape hne n,
        nonlinearSheetCoordinatePosteriorDensity epsilon w := by
  calc
    (∫ z in periodicSelectedSheetCell hnonescape hne n,
        periodicPosteriorDensity epsilon z) =
        ∫ z in originalSelectedOpenSheetCell hnonescape hne n,
          periodicPosteriorDensity epsilon z :=
      (originalSelectedOpenSheetCell_integral_eq_original
        hnonescape hne n _).symm
    _ = ∫ z in originalSelectedOpenSheetCell hnonescape hne n,
          (1 - 2 * z.2) * nonlinearSheetCoordinatePosteriorDensity epsilon
            (nonlinearSheetChart z) := by
      apply setIntegral_congr_fun
        (originalSelectedOpenSheetCell_measurable hnonescape hne n)
      intro z hz
      exact (nonlinearSheetCoordinatePosterior_pullback epsilon hz.2).symm
    _ = _ := (nonlinearSheetChart_integralOn_image_eq_explicit _
      (originalSelectedOpenSheetCell_measurable hnonescape hne n)
      Set.inter_subset_right _).symm

/-- This *does* give an `O(ε)` budget for the new sheet-image allocation:
it is the already proved sharp finite-noise budget on exactly the original
selected physical sheet cells, transported through the exact new inverse
density identity. It is not a new tail estimate beyond those selected cells. -/
theorem originalSelectedSheet_nonlinearImage_tsum_mass_le_sharpBudget
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' n : ℕ,
      ∫ w in nonlinearSheetChart ''
        originalSelectedOpenSheetCell hnonescape hne n,
        nonlinearSheetCoordinatePosteriorDensity epsilon w) ≤
      epsilon * periodicSharpSheetGaussianBudget := by
  calc
    (∑' n : ℕ,
      ∫ w in nonlinearSheetChart ''
        originalSelectedOpenSheetCell hnonescape hne n,
        nonlinearSheetCoordinatePosteriorDensity epsilon w) =
        ∑' n : ℕ, ∫ z in periodicSelectedSheetCell hnonescape hne n,
          periodicPosteriorDensity epsilon z := by
        apply tsum_congr
        intro n
        exact (originalSelectedSheetCell_posterior_integral_eq_nonlinearImage
          hnonescape hne n epsilon).symm
    _ ≤ epsilon * periodicSharpSheetGaussianBudget :=
      periodic_selectedSheetCell_tsum_mass_le_sharpGaussianBudget
        hnonescape hne hepsilon

end
end VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927

#print axioms VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927.nonlinearSheetChart_image_source_eq
#print axioms VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927.nonlinearSheetCoordinatePrior_le_tangentGaussian_over_sqrt
#print axioms VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927.nonlinearSheetCoordinatePosterior_le_gaussian_normal_envelope
#print axioms VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927.nonlinearSheetCoordinatePosterior_safe_gaussian_envelope
#print axioms VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927.originalSelectedSheetCell_posterior_integral_eq_nonlinearImage
#print axioms VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927.originalSelectedSheet_nonlinearImage_tsum_mass_le_sharpBudget
