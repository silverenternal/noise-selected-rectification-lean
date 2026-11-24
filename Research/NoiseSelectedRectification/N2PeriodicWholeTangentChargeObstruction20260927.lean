import Research.NoiseSelectedRectification.N2WholeTangentGramObstruction20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative
import Research.NoiseSelectedRectification.P2NSRSPeriodicNormalGram
import Research.NoiseSelectedRectification.P2NSRSPeriodicCleanCompatibility

/-! The true periodic sheet/isolated-point fibre has a uniform F-side normal
Gram ceiling, so the crude full-tangent cell charge is nonsummable on its
actual selected allocation whenever the allocation's explicit nonescape
premise is supplied. -/

namespace VPSP.N2PeriodicWholeTangentChargeObstruction20260927

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSPeriodicNormalGram
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.N2SelectedCellSublevelFromGaussianEnvelope20260926
open VPSP.N2WholeTangentGramObstruction20260927

noncomputable section

theorem sqrt_two_le_pi : Real.sqrt 2 ≤ Real.pi := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-- Every point on either component of the literal periodic zero fibre has
intrinsic normal Gram at most π. No selector or compactness premise is used. -/
theorem periodic_normalGram_le_pi_of_mem_zeroFibre
    {x : NSRSAmbient 2} (hx : x ∈ periodicNSRSSkeleton.zeroFibre) :
    periodicNSRSSkeleton.normalGram x ≤ Real.pi := by
  rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion] at hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  cases a with
  | inl u =>
      let s : ℝ := (planeToPair x).1
      have hzero : (planeToPair x).2 = 0 := ha
      have hpoint : x = pairToPlane (periodicSheetPoint s) := by
        rw [← pairToPlane_planeToPair x]
        congr 1
        exact Prod.ext rfl hzero
      rw [hpoint]
      exact (periodicNSRSSkeleton_normalGram_on_sheet_le_sqrt_two s).trans sqrt_two_le_pi
  | inr n =>
      have hpoint : x = pairToPlane (periodicIsolatedPoint n) := ha
      rw [hpoint, periodicNSRSSkeleton_normalGram_at_isolatedPoint]

/-- The literal periodic selected bases inherit the same F-side bound from
their stratum membership. Canonical nonescape remains a visible premise. -/
theorem periodic_selectedBase_normalGram_le_pi
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    periodicNSRSSkeleton.normalGram
      (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) ≤ Real.pi := by
  apply periodic_normalGram_le_pi_of_mem_zeroFibre
  rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion]
  exact mem_iUnion.mpr ⟨nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
    (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).property⟩

/-- Hence summing the old whole-space tangent coefficients cannot provide
the periodic nonlinear selected tail. This does not concern the actual cell
likelihoods or a sharper physical tangent-occupancy charge. -/
theorem periodic_explicitSublevelCharges_tsum_eq_top
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {mu : Measure (NSRSAmbient 2)}
    (prior : GaussianPriorCompatibility periodicNSRSSkeleton mu) :
    (∑' n, ENNReal.ofReal
      (selectedCellExplicitSublevelCharge periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership
        hnonescape hne n prior)) = ∞ := by
  exact explicitSublevelCharges_tsum_eq_top_of_intrinsicGram_ceiling
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne prior
    Real.pi_pos (periodic_selectedBase_normalGram_le_pi hnonescape hne)

end
end VPSP.N2PeriodicWholeTangentChargeObstruction20260927

#print axioms VPSP.N2PeriodicWholeTangentChargeObstruction20260927.periodic_normalGram_le_pi_of_mem_zeroFibre
#print axioms VPSP.N2PeriodicWholeTangentChargeObstruction20260927.periodic_selectedBase_normalGram_le_pi
#print axioms VPSP.N2PeriodicWholeTangentChargeObstruction20260927.periodic_explicitSublevelCharges_tsum_eq_top
