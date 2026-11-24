import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceTailTransfer

/-!
# Physical canonical-tail transfer from intrinsic slice charge

This module turns the existing summable canonical zero-slice charge into a
uniform bound for the actual countable physical tail, conditional on the
missing same-cell local comparison.  It adds no allocation or envelope: the
tail is the original shifted near-level canonical allocation.
-/

namespace VPSP.P2NSRSCanonicalSlicePhysicalTail

open Filter MeasureTheory Set Topology
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSCanonicalSliceTailTransfer VPSP.P2NSRSIntrinsicGqBudget

noncomputable section

/-- A uniform same-cell charge bound reassembles into a uniform bound for the
actual shifted physical tail.  The local comparison is deliberately explicit:
the zero-slice budget alone cannot imply it for a positive-volume cell with an
empty allocated slice. -/
theorem exists_canonicalPhysicalTail_integral_lt_of_local_sliceCharge_bound
    {d m : ℕ} {ι Parameter : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    {mu : Measure (NSRSAmbient d)} (density : Parameter → NSRSAmbient d → ℝ)
    (hdensity_integrable : ∀ parameter, Integrable (density parameter) mu)
    (hdensity_nonneg : ∀ parameter x, 0 ≤ density parameter x)
    (constant : ℝ) (hconstant_nonneg : 0 ≤ constant)
    (hlocal_charge : ∀ parameter n,
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        density parameter x ∂mu) ≤ constant *
          (sliceCharge q data hclean howner hnonescape hne stratumDim n).toNNReal)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ parameter,
      (∫ x in ⋃ n, nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (n + N),
        density parameter x ∂mu) < eta := by
  obtain ⟨N, hN⟩ := uniformTail_of_local_canonicalSliceCharge_bound
    q data hclean howner hnonescape hne stratumDim hbudget
    (fun parameter n =>
      ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        density parameter x ∂mu)
    constant hconstant_nonneg
    (fun parameter n => integral_nonneg fun x => hdensity_nonneg parameter x)
    hlocal_charge heta
  refine ⟨N, fun parameter => ?_⟩
  have hshift_disjoint : Pairwise (Function.onFun Disjoint fun n : ℕ =>
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (n + N)) := by
    intro i j hij
    apply pairwiseDisjoint_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
    intro h
    exact hij (Nat.add_right_cancel h)
  have htail_integrable : IntegrableOn (density parameter)
      (⋃ n, nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (n + N)) mu :=
    (hdensity_integrable parameter).integrableOn
  rw [integral_iUnion
    (fun n => measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (n + N))
    hshift_disjoint htail_integrable]
  exact hN parameter

end

end VPSP.P2NSRSCanonicalSlicePhysicalTail

#print axioms
  VPSP.P2NSRSCanonicalSlicePhysicalTail.exists_canonicalPhysicalTail_integral_lt_of_local_sliceCharge_bound
