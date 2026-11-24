import Research.NoiseSelectedRectification.N2PeriodicSelectedSheetTailGeometry20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicP1Calibration

/-! A finite-noise common physical Gaussian budget on the original periodic
selected cells, restricted to the literal sheet tube.  The countable family
is charged once, by the whole-sheet integral. -/

namespace VPSP.N2PeriodicSharpSheetSelectedBudget20260927

open Set MeasureTheory
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1TwoNormalGaussianMass
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration

noncomputable section

def periodicSharpSheetGaussianBudget : ℝ :=
  Real.sqrt (Real.pi / (1 / 2 : ℝ)) *
    Real.sqrt (Real.pi / (1 / 8 : ℝ))

/-- The exact whole-sheet mass is bounded by the integral of the optimal-rate
separable Gaussian envelope, uniformly for positive noise. -/
theorem periodic_sheetTube_mass_le_sharpGaussianBudget
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in periodicSheetTube,
      periodicPosteriorDensity epsilon z ∂volume) ≤
      epsilon * periodicSharpSheetGaussianBudget := by
  rw [periodicSheetTube_integral_eq_epsilon_mul_periodicSheetRescaledDensity
    hepsilon]
  have hmajor : (∫ p : ℝ × ℝ, periodicSheetRescaledDensity epsilon p ∂volume) ≤
      ∫ p : ℝ × ℝ, periodicSheetRescaledMajorant p ∂volume := by
    apply integral_mono
      (integrable_periodicSheetRescaledDensity hepsilon)
      integrable_periodicSheetRescaledMajorant
    intro p
    exact (periodicSheetRescaledDensity_le_majorant hepsilon p).2
  have hM : (∫ p : ℝ × ℝ, periodicSheetRescaledMajorant p ∂volume) =
      periodicSharpSheetGaussianBudget := by
    convert integral_twoNormalGaussianProfile (1 / 2 : ℝ) (1 / 8 : ℝ) using 1
    · congr 1
      funext p
      unfold periodicSheetRescaledMajorant twoNormalGaussianProfile
      congr 1 <;> congr 1 <;> ring
    · rfl
  rw [hM] at hmajor
  exact mul_le_mul_of_nonneg_left hmajor hepsilon.le

/-- The literal physical preimage of one original canonical selected cell,
intersected with the existing physical sheet tube. -/
def periodicSelectedSheetCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  pairToPlane ⁻¹' nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∩
      periodicSheetTube

/-- The actual selected sheet intersections, with no substitute atlas, have
one common finite-noise Gaussian budget under countable reassembly. -/
theorem periodic_selectedSheetCell_tsum_mass_le_sharpGaussianBudget
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' n : ℕ, ∫ z in periodicSelectedSheetCell hnonescape hne n,
      periodicPosteriorDensity epsilon z ∂volume) ≤
        epsilon * periodicSharpSheetGaussianBudget := by
  let C := periodicSelectedSheetCell hnonescape hne
  have hC : ∀ n, MeasurableSet (C n) := by
    intro n
    exact ((measurableSet_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne n).preimage
      measurableEmbedding_pairToPlane.measurable).inter measurableSet_periodicSheetTube
  have hdis : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    change Disjoint (C i) (C j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hbase := pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hij
    exact Set.disjoint_left.mp hbase hzi.1 hzj.1
  have hsum : (∑' n : ℕ, ∫ z in C n,
      periodicPosteriorDensity epsilon z ∂volume) =
      ∫ z in ⋃ n, C n, periodicPosteriorDensity epsilon z ∂volume := by
    exact (integral_iUnion hC hdis
      (integrable_periodicPosteriorDensity epsilon).integrableOn).symm
  have hsubset : (⋃ n, C n) ⊆ periodicSheetTube := by
    intro z hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    exact hn.2
  change (∑' n : ℕ, ∫ z in C n,
      periodicPosteriorDensity epsilon z ∂volume) ≤ _
  rw [hsum]
  calc
    (∫ z in ⋃ n, C n, periodicPosteriorDensity epsilon z ∂volume) ≤
        ∫ z in periodicSheetTube,
          periodicPosteriorDensity epsilon z ∂volume := by
      apply setIntegral_mono_set
        (integrable_periodicPosteriorDensity epsilon).integrableOn
      · exact Filter.Eventually.of_forall fun z =>
          periodicPosteriorDensity_nonneg epsilon z
      · exact Filter.Eventually.of_forall fun z hz => hsubset hz
    _ ≤ epsilon * periodicSharpSheetGaussianBudget :=
      periodic_sheetTube_mass_le_sharpGaussianBudget hepsilon

end
end VPSP.N2PeriodicSharpSheetSelectedBudget20260927

#print axioms VPSP.N2PeriodicSharpSheetSelectedBudget20260927.periodic_sheetTube_mass_le_sharpGaussianBudget
#print axioms VPSP.N2PeriodicSharpSheetSelectedBudget20260927.periodic_selectedSheetCell_tsum_mass_le_sharpGaussianBudget
