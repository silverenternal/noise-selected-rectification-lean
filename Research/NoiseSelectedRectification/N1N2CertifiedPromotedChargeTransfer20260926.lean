import Research.NoiseSelectedRectification.N1CertifiedAllocationFiniteNoiseGeometry20260925
import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge

/-!
# Common exact-fibre refinement of the certified and promoted allocations

The two allocations have independently selected ambient covers.  Their
intersection on the literal zero fibre is nevertheless a genuine common
refinement.  Its owner and intrinsic charge are derived from the existing
F-side definitions; no matching of the two index sequences is assumed.
-/

namespace VPSP.N1N2CertifiedPromotedChargeTransfer20260926

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalSliceCharge
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925
open VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)
  (stratumDim : ι → ℕ)
  (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
  (owner : ℕ → ι)

/-- The literal common exact-fibre cell, indexed by both original allocations. -/
def commonBaseCell (i k : ℕ) : Set (NSRSAmbient d) :=
  (A.anchored.ambientCell i ∩ data.zeroFibre) ∩
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k

theorem commonBaseCell_subset_promotedSlice (i k : ℕ) :
    commonBaseCell data hclean howner hnonescape hne A i k ⊆
      nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne k := by
  intro z hz
  have hzcell := hz.2
  have hzfiber : data.forward z = data.target := by
    simpa only [NSRSFibreSkeleton.zeroFibre, NSRSFibreSkeleton.residual,
      Set.mem_setOf_eq, sub_eq_zero] using hz.1.2
  refine ⟨hzcell, ?_⟩
  exact (forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell
    data hclean howner hnonescape hne k hzcell).mp hzfiber

/-- A nonempty common base cell has the same literal stratum owner on both
sides.  This equality uses the skeleton's disjointness, not index alignment. -/
theorem commonBaseCell_owner_eq (i k : ℕ)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (hz : (commonBaseCell data hclean howner hnonescape hne A i k).Nonempty) :
    owner i = nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k := by
  rcases hz with ⟨z, hz⟩
  by_contra hne_owner
  have hleft := hexact.cell_owned i hz.1
  have hright := (commonBaseCell_subset_promotedSlice
    data hclean howner hnonescape hne A i k hz).2
  exact (Set.disjoint_left.mp (data.strata_pairwise_disjoint hne_owner)) hleft hright

/-- Both definitions use exactly the same promoted intrinsic `G_q` measure.
The cross-cell therefore charges the existing N2 child by monotonicity. -/
theorem commonBaseCell_gqCharge_le_sliceCharge (q i k : ℕ) :
    intrinsicGqMeasure q data hclean stratumDim
      (commonBaseCell data hclean howner hnonescape hne A i k) ≤
      sliceCharge q data hclean howner hnonescape hne stratumDim k := by
  change intrinsicGqMeasure q data hclean stratumDim _ ≤
    intrinsicGqMeasure q data hclean stratumDim _
  exact measure_mono (commonBaseCell_subset_promotedSlice
    data hclean howner hnonescape hne A i k)

/-- Every N1 exact-fibre cell is reassembled by all its intersections with
the original promoted N2 cells.  No one-child selector is involved. -/
theorem commonBaseCell_iUnion_eq (i : ℕ) :
    (⋃ k, commonBaseCell data hclean howner hnonescape hne A i k) =
      A.anchored.ambientCell i ∩ data.zeroFibre := by
  apply Set.Subset.antisymm
  · intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨k, hk⟩
    exact hk.1
  · intro z hz
    have hcover := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hz.2
    rcases Set.mem_iUnion.mp hcover with ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, ⟨hz, hk⟩⟩

/-- Exact intrinsic-charge transfer into the countable common refinement.
This is the bridge available from the F-side definitions alone. -/
theorem allocatedGqCharge_eq_tsum_commonBaseCell (q i : ℕ) :
    allocatedGqCharge q data hclean stratumDim A i =
      ∑' k, intrinsicGqMeasure q data hclean stratumDim
        (commonBaseCell data hclean howner hnonescape hne A i k) := by
  have hzero : MeasurableSet data.zeroFibre := by
    rw [data.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun alpha => data.stratum_measurable alpha
  have hmeas : ∀ k, MeasurableSet
      (commonBaseCell data hclean howner hnonescape hne A i k) := by
    intro k
    exact ((A.anchored.ambient_measurable i).inter hzero).inter
      (measurableSet_nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne k)
  have hdisj : Pairwise (Function.onFun Disjoint
      (commonBaseCell data hclean howner hnonescape hne A i)) := by
    intro k l hkl
    exact (pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne hkl).mono
        (fun _ hz => hz.2) (fun _ hz => hz.2)
  unfold allocatedGqCharge
  rw [← commonBaseCell_iUnion_eq data hclean howner hnonescape hne A i]
  exact measure_iUnion hdisj hmeas

/-- The existing N1 finite-noise estimate can be charged through the same
common refinement.  The centre factor remains attached to the N1 parent;
moving that factor onto N2 children needs further quantitative geometry. -/
theorem certifiedFiniteNoiseMass_le_commonBaseCharge
    {mu : Measure (NSRSAmbient d)}
    (prior : VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility data mu)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (hgeometry : HasStrengthenedFiniteNoiseCells data hclean A owner)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (q i : ℕ) :
    certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i ≤
      integratedFiniteNoiseCentreBound data hclean prior
        (A.anchored.center i : NSRSAmbient d) *
        (∑' k, intrinsicGqMeasure q data hclean stratumDim
          (commonBaseCell data hclean howner hnonescape hne A i k)) := by
  calc
    certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i ≤
        allocatedPromotedFiniteNoiseCharge data hclean prior stratumDim A owner i :=
      certifiedFiniteNoiseMass_le_promotedCharge data hclean prior stratumDim A owner
        hexact hgeometry hepsilon i
    _ ≤ integratedFiniteNoiseCentreBound data hclean prior
          (A.anchored.center i : NSRSAmbient d) *
          allocatedGqCharge q data hclean stratumDim A i :=
      allocatedPromotedFiniteNoiseCharge_le_weightedGqCharge q data hclean prior
        stratumDim A owner hexact i
    _ = _ := by rw [allocatedGqCharge_eq_tsum_commonBaseCell
      data hclean howner hnonescape hne stratumDim A q i]

end
end VPSP.N1N2CertifiedPromotedChargeTransfer20260926

#print axioms VPSP.N1N2CertifiedPromotedChargeTransfer20260926.commonBaseCell_subset_promotedSlice
#print axioms VPSP.N1N2CertifiedPromotedChargeTransfer20260926.commonBaseCell_owner_eq
#print axioms VPSP.N1N2CertifiedPromotedChargeTransfer20260926.commonBaseCell_gqCharge_le_sliceCharge
#print axioms VPSP.N1N2CertifiedPromotedChargeTransfer20260926.allocatedGqCharge_eq_tsum_commonBaseCell
#print axioms VPSP.N1N2CertifiedPromotedChargeTransfer20260926.certifiedFiniteNoiseMass_le_commonBaseCharge
