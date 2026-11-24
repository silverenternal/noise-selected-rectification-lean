import Research.NoiseSelectedRectification.N2SelectedZeroSectionWeightedGqBudget20260926
import Research.NoiseSelectedRectification.N1AffineCramerNormalGram20260924
import Research.NoiseSelectedRectification.N1GenericNormalGramQuantitativeComparison20260925

/-! F-side certificates for the live normal Gram on allocated zero slices. -/

namespace VPSP.N2LiveNormalGramFsideBound20260926

open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.N1GenericNormalGramQuantitativeComparison20260925
open VPSP.N1AffineCramerNormalGram20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

/-- A pointwise bound on the actual F-side derivative controls the live Gram
with the actual normal dimension. -/
theorem normalGram_le_derivative_bound_pow
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (z : NSRSAmbient d)
    (M : ℝ) (hM : 0 ≤ M)
    (hderiv : ∀ v, ‖fderiv ℝ data.forward z v‖ ≤ M * ‖v‖) :
    data.normalGram z ≤
      M ^ Module.finrank ℝ (submersionNormalSpace data.forward z) := by
  unfold NSRSFibreSkeleton.normalGram
  apply normalGramFactor_le_pow_of_norm_le_mul _ M hM
  intro v
  rw [norm_rankSelectedNormalRestriction_apply]
  change ‖fderiv ℝ data.forward z (v : NSRSAmbient d)‖ ≤ M * ‖v‖
  simpa using hderiv (v : NSRSAmbient d)

/-- One global bound on the actual derivative supplies the uniform constant
needed on every cell of the literal near-level allocation. -/
theorem allocatedStratumSlices_normalGram_le_of_bounded_derivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (M : ℝ) (hM : 1 ≤ M)
    (hderiv : ∀ n z, z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n →
      ∀ v, ‖fderiv ℝ data.forward z v‖ ≤ M * ‖v‖) :
    ∀ n z, z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n →
      data.normalGram z ≤ M ^ d := by
  intro n z hz
  have hpoint := normalGram_le_derivative_bound_pow data z M (zero_le_one.trans hM)
    (hderiv n z hz)
  have hdim : Module.finrank ℝ (submersionNormalSpace data.forward z) ≤ d := by
    simpa [NSRSAmbient] using
      (submersionNormalSpace data.forward z).finrank_le
  exact hpoint.trans (pow_le_pow_right₀ hM hdim)

/-- The affine witness gives the budget's exact geometric premise on each
literal allocated stratum slice, with one uniform constant. -/
theorem affine_allocatedStratumSlice_normalGram_le_one
    (hnescape : HasCanonicalNearLevelNonescape
      affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ∀ n z, z ∈ nearLevelCanonicalAllocatedStratumSlice
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnescape hne n →
      affineSheetNSRSSkeleton.normalGram z ≤ (1 : ℝ) := by
  intro n z hz
  rw [affineSheetNSRSSkeleton_normalGram_eq_one]

#print axioms normalGram_le_derivative_bound_pow
#print axioms allocatedStratumSlices_normalGram_le_of_bounded_derivative
#print axioms affine_allocatedStratumSlice_normalGram_le_one

end
end VPSP.N2LiveNormalGramFsideBound20260926
