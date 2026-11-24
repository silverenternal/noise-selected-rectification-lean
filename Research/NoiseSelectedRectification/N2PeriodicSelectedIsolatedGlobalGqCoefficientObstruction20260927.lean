import Research.NoiseSelectedRectification.N2PeriodicSelectedIsolatedFullCellGq20260927
import Research.NoiseSelectedRectification.N1PeriodicChosenIFTSourceNonescapeObstruction20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicRootEnvelope

/-! The canonical nonescape certificate makes the isolated determinant floors
uniform, but the base Gaussian cancellation in the generic full-cell `G_q`
coefficient leaves a nonsummable root-lattice majorant already at `q = 0`. -/

namespace VPSP.N2PeriodicSelectedIsolatedGlobalGqCoefficientObstruction20260927

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPeriodicNormalGram
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927
open VPSP.N1PeriodicChosenIFTSourceNonescapeObstruction20260927

noncomputable section

/-- Nonescape supplies one determinant floor for all actual original
isolated-labelled selected owners, including empty duplicate owners. -/
theorem exists_uniform_original_isolated_selected_determinant_floor
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (k : ℤ),
      nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k →
      δ ≤ selectedCellDeterminantFloor periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  obtain ⟨N, hN⟩ :=
    canonical_nonescape_forces_bounded_original_isolated_grid_index hnonescape
  refine ⟨1 / ((N : ℝ) + 1), by positivity, ?_⟩
  intro n k hlabel
  have hbase := originalSelected_isolatedLabel_has_rootCentre hnonescape hne n k hlabel
  have hindex : reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership
      (nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
        (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) ≤ N := by
    change (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).1 = Sum.inr k at hlabel
    change ((nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 : Plane) =
        pairToPlane (periodicIsolatedPoint k) at hbase
    change reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).1
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 ≤ N
    generalize hi : nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = i at hlabel hbase ⊢
    cases i with
    | mk alpha x =>
      cases alpha with
      | inl u => cases hlabel
      | inr j =>
        have hjk : j = k := by simpa using hlabel
        subst j
        have hx : x = isolatedRootStratumPoint k := Subtype.ext hbase
        subst x
        exact hN k
  have hden :
      (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership
        (nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
        (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) : ℝ) + 1 ≤
      (N : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hindex
  simpa only [selectedCellDeterminantFloor] using
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) <
      (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership
        (nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
        (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) : ℝ) + 1) hden)

/-- At exponent zero, the intrinsic root density is exactly four Gaussian
weights divided by the normal Gram. Multiplying by the base factor already
present in the generic full-cell coefficient cancels all root decay. -/
theorem baseFactor_mul_rootGzero_eq_constant (k : ℤ) :
    Real.exp (‖pairToPlane (periodicIsolatedPoint k)‖ ^ 2 / 2) *
      closedGridDerivedIntrinsicGqIntegrand 0 periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff
        (pairToPlane (periodicIsolatedPoint k)) = 4 / Real.pi := by
  unfold closedGridDerivedIntrinsicGqIntegrand
  simp only [pow_zero]
  rw [periodicNSRSSkeleton_normalGram_at_isolatedPoint]
  change Real.exp (‖pairToPlane (periodicIsolatedPoint k)‖ ^ 2 / 2) *
    (Real.exp (-‖pairToPlane (periodicIsolatedPoint k)‖ ^ 2 / 2) /
      Real.pi * (1 + 1 + 1 + 1)) = 4 / Real.pi
  calc
    _ = (Real.exp (‖pairToPlane (periodicIsolatedPoint k)‖ ^ 2 / 2) *
        Real.exp (-‖pairToPlane (periodicIsolatedPoint k)‖ ^ 2 / 2)) *
        (4 / Real.pi) := by ring
    _ = 4 / Real.pi := by rw [← Real.exp_add]; simp; ring

/-- Hence the direct rootwise majorant formed by the base factor and the
intrinsic `G_0` density has infinite sum on the isolated integer lattice.
This is an obstruction to summing this *coefficient certificate*, not a
claim that the actual cell likelihood or a sharper weighted bound diverges. -/
theorem baseFactor_rootGzero_tsum_eq_top :
    (∑' k : ℤ, ENNReal.ofReal
      (Real.exp (‖pairToPlane (periodicIsolatedPoint k)‖ ^ 2 / 2) *
        closedGridDerivedIntrinsicGqIntegrand 0 periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff
          (pairToPlane (periodicIsolatedPoint k)))) = ∞ := by
  simp_rw [baseFactor_mul_rootGzero_eq_constant]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)

end
end VPSP.N2PeriodicSelectedIsolatedGlobalGqCoefficientObstruction20260927

#print axioms VPSP.N2PeriodicSelectedIsolatedGlobalGqCoefficientObstruction20260927.exists_uniform_original_isolated_selected_determinant_floor
#print axioms VPSP.N2PeriodicSelectedIsolatedGlobalGqCoefficientObstruction20260927.baseFactor_mul_rootGzero_eq_constant
#print axioms VPSP.N2PeriodicSelectedIsolatedGlobalGqCoefficientObstruction20260927.baseFactor_rootGzero_tsum_eq_top
