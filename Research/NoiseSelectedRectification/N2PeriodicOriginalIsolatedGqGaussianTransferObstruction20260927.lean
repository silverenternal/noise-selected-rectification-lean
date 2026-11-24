import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedLabelPartition20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicRootEnvelope

/-! A precise obstruction to obtaining the isolated-label `G_q` comparison
from radius-at-most-one alone. The root projection preserves Gaussian weight
at the root, whereas a source point displaced away from the origin by a fixed
amount has arbitrarily smaller Gaussian weight as the root escapes. -/

namespace VPSP.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSPeriodicRootEnvelope
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

/-- Every literal isolated label of the original selected allocation has
the corresponding literal isolated root as its canonical base. -/
theorem originalSelected_isolatedLabel_has_rootCentre
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k) :
    (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (periodicIsolatedPoint k) := by
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let x : Plane := i.2
  have hmem := i.2.property
  have hi : i.1 = Sum.inr k := hlabel
  change x ∈ periodicPlaneStratum i.1 at hmem
  rw [hi] at hmem
  change x = pairToPlane (periodicIsolatedPoint k) at hmem
  exact hmem

/-- The literal projected intrinsic `G_q` density at an actual isolated
selected base has one uniform numerical bound. The remaining chart charge
problem is transport of this root weight through the whole source cell. -/
theorem originalSelected_isolatedLabel_rootGq_le_uniform
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k) :
    closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 ≤
      (1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi := by
  rw [originalSelected_isolatedLabel_has_rootCentre hnonescape hne n k hlabel]
  have hG := periodicIsolated_closedGridIntrinsicGq_le_gaussianEnvelope q k
  have hC : 0 ≤ (1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) /
      Real.pi := by positivity
  have hE : Real.exp (-((k : ℝ) ^ 2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (k : ℝ)])
  exact hG.trans (by simpa using mul_le_mul_of_nonneg_left hE hC)

/-- The root Gaussian cannot be bounded by a universal multiple of the
source Gaussian on a fixed outward tangential displacement. This rules out
the naive pointwise proof of isolated projected-`G_q` charging using only a
uniform radius bound. It does not assert that a particular original owner
cell contains these test points. -/
theorem no_uniform_root_to_outward_source_gaussian
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ x : ℝ, 0 ≤ x ∧
      C * Real.exp (-((x + 1) ^ 2) / 2) < Real.exp (-(x ^ 2) / 2) := by
  refine ⟨C + 1, by linarith, ?_⟩
  have hbase : 0 < Real.exp (-((C + 2) ^ 2) / 2) := Real.exp_pos _
  have hexp : C < Real.exp (C + 3 / 2) := by
    have h := Real.add_one_le_exp (C + 3 / 2)
    linarith
  have hid : Real.exp (-(C + 2) ^ 2 / 2) * Real.exp (C + 3 / 2) =
      Real.exp (-(C + 2) ^ 2 / 2 + (C + 3 / 2)) := by rw [← Real.exp_add]
  have hsq : -((C + 2) ^ 2) / 2 + (C + 3 / 2) = -((C + 1) ^ 2) / 2 := by ring
  have hmul := mul_lt_mul_of_pos_left hexp hbase
  rw [hid, hsq] at hmul
  simpa only [show C + 1 + 1 = C + 2 by ring, mul_comm] using hmul

#print axioms originalSelected_isolatedLabel_has_rootCentre
#print axioms originalSelected_isolatedLabel_rootGq_le_uniform
#print axioms no_uniform_root_to_outward_source_gaussian

end
end VPSP.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927
