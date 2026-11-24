import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedInverseDensity20260927

/-! One-time countable source and image reassembly for the original
disjointified isolated-label selected allocation under the new explicit
upper-strip COV chart. -/

namespace VPSP.N2PeriodicExplicitIsolatedCountableImageAssembly20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927
open VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.P1PeriodicMixedCodimensionGaussianTail

noncomputable section

/-- Original owner index `n`, intersected with the original isolated-label
subunion; no replacement source enumeration is introduced. -/
def originalIsolatedOwnerPairCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  (pairToPlane ⁻¹' nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) ∩
      originalSelectedIsolatedPairSet hnonescape hne

theorem originalIsolatedOwnerPairCell_measurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (originalIsolatedOwnerPairCell hnonescape hne n) := by
  exact ((measurableSet_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne n).preimage
    measurableEmbedding_pairToPlane.measurable).inter
      (originalSelectedIsolatedPairSet_measurable hnonescape hne)

theorem originalIsolatedOwnerPairCell_pairwise_disjoint
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint (originalIsolatedOwnerPairCell hnonescape hne)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hzi hzj
  exact Set.disjoint_left.mp
    (pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hij)
      hzi.1 hzj.1

theorem originalIsolatedOwnerPairCell_union_eq
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ n : ℕ, originalIsolatedOwnerPairCell hnonescape hne n) =
      originalSelectedIsolatedPairSet hnonescape hne := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    exact hn.2
  · intro hz
    have halloc := originalSelectedIsolatedLabelUnion_subset_allocatedRegion
      hnonescape hne hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp halloc
    exact Set.mem_iUnion.mpr ⟨n, ⟨hn, hz⟩⟩

theorem originalIsolatedOwnerPairCell_image_measurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (isolatedCOVChart ''
      originalIsolatedOwnerPairCell hnonescape hne n) := by
  have hsub : originalIsolatedOwnerPairCell hnonescape hne n ⊆ isolatedCOVSource :=
    Set.inter_subset_right.trans
      (originalSelectedIsolatedPairSet_subset_explicit_source hnonescape hne)
  exact measurable_image_of_fderivWithin
    (originalIsolatedOwnerPairCell_measurable hnonescape hne n)
    (fun z _ => (isolatedCOVChart_hasFDerivAt z).hasFDerivWithinAt)
    (isolatedCOVChart_injOn.mono hsub)

theorem originalIsolatedOwnerPairCell_images_pairwise_disjoint
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (fun n => isolatedCOVChart '' originalIsolatedOwnerPairCell hnonescape hne n)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro w hwi hwj
  obtain ⟨x, hxi, rfl⟩ := hwi
  obtain ⟨y, hyj, hxy⟩ := hwj
  have hsource : ∀ n, originalIsolatedOwnerPairCell hnonescape hne n ⊆
      isolatedCOVSource := fun n => Set.inter_subset_right.trans
        (originalSelectedIsolatedPairSet_subset_explicit_source hnonescape hne)
  have hsame : x = y := isolatedCOVChart_injOn
    (hsource i hxi) (hsource j hyj) hxy.symm
  subst y
  exact Set.disjoint_left.mp
    (originalIsolatedOwnerPairCell_pairwise_disjoint hnonescape hne hij)
      hxi hyj

/-- The new chart images of the exact original isolated owner cells sum
once, with no hidden multiplicity or substitute owner enumeration. -/
theorem originalIsolatedOwnerPairCell_image_integral_tsum
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) :
    (∑' n : ℕ, ∫ w in isolatedCOVChart ''
      originalIsolatedOwnerPairCell hnonescape hne n,
      isolatedCOVCoordinatePosteriorDensity epsilon w) =
      ∫ w in isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne,
        isolatedCOVCoordinatePosteriorDensity epsilon w := by
  have hunion :
      (⋃ n : ℕ, isolatedCOVChart '' originalIsolatedOwnerPairCell hnonescape hne n) =
        isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne := by
    rw [← Set.image_iUnion, originalIsolatedOwnerPairCell_union_eq]
  rw [← hunion]
  have hint : IntegrableOn (isolatedCOVCoordinatePosteriorDensity epsilon)
      (⋃ n : ℕ, isolatedCOVChart '' originalIsolatedOwnerPairCell hnonescape hne n)
      volume := by
    rw [hunion]
    exact originalSelectedIsolated_explicitImage_density_integrableOn
      hnonescape hne epsilon
  exact (integral_iUnion
    (fun n => originalIsolatedOwnerPairCell_image_measurable hnonescape hne n)
    (originalIsolatedOwnerPairCell_images_pairwise_disjoint hnonescape hne)
    hint).symm

/-- The countable image sum of the actual original isolated-label owners
inherits the existing `O(ε²)` likelihood charge exactly once. -/
theorem originalIsolatedOwnerPairCell_image_tsum_rankTwo
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    standardGaussianNormalizingConstant 2 *
      (∑' n : ℕ, ∫ w in isolatedCOVChart ''
        originalIsolatedOwnerPairCell hnonescape hne n,
        isolatedCOVCoordinatePosteriorDensity epsilon w) ≤
      (powerShellConstant 2 *
        (16 * ((2 * gaussianPDFReal 0 1 0) *
          (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
            ∑' i : ℕ, periodicIsolatedGaussianBudget i))) + 512) *
        epsilon ^ 2 := by
  rw [originalIsolatedOwnerPairCell_image_integral_tsum hnonescape hne epsilon]
  exact originalSelectedIsolated_explicitImage_likelihood_rankTwo
    hnonescape hne hepsilon

end
end VPSP.N2PeriodicExplicitIsolatedCountableImageAssembly20260927

#print axioms VPSP.N2PeriodicExplicitIsolatedCountableImageAssembly20260927.originalIsolatedOwnerPairCell_image_integral_tsum
#print axioms VPSP.N2PeriodicExplicitIsolatedCountableImageAssembly20260927.originalIsolatedOwnerPairCell_image_tsum_rankTwo
