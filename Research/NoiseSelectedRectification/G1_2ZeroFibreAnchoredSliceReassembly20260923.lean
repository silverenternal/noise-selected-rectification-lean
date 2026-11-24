import Research.NoiseSelectedRectification.G1_2ZeroFibreAnchoredSliceAllocation20260923

/-!
# Reassembly of zero-fibre anchored physical bases

The strengthened anchored allocation does more than realize each local base
as an actual tangent-slice image: its pairwise-disjoint physical bases
reassemble the literal zero fibre.  This is a zero-fibre statement only; it
makes no assertion about a canonical near-level allocation or normal tubes.
-/
namespace VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923

open MeasureTheory Set
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2ActualTangentSliceArea

noncomputable section

/-- For any ambient cell, its literal physical base is its intersection with
the derived zero fibre. -/
theorem canonicalOwnedPhysicalBase_eq_inter_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (cell : Set (NSRSAmbient d)) :
    canonicalOwnedPhysicalBase data cell = cell ∩ data.zeroFibre := by
  ext z
  simp [canonicalOwnedPhysicalBase, NSRSFibreSkeleton.zeroFibre,
    NSRSFibreSkeleton.residual, sub_eq_zero]

/-- The literal physical bases of an anchored allocation cover exactly the
literal zero fibre. -/
theorem iUnion_canonicalOwnedPhysicalBase_eq_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : ZeroFibreAnchoredSliceAllocation data hclean) :
    ⋃ i, canonicalOwnedPhysicalBase data (A.ambientCell i) = data.zeroFibre := by
  ext z
  constructor
  · intro hzUnion
    rcases Set.mem_iUnion.mp hzUnion with ⟨i, hz⟩
    change z ∈ A.ambientCell i ∩ {z | data.forward z = data.target} at hz
    simpa [NSRSFibreSkeleton.zeroFibre, NSRSFibreSkeleton.residual, sub_eq_zero] using hz.2
  · intro hz
    obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp (A.zeroFibre_covered hz)
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change z ∈ A.ambientCell i ∩ {z | data.forward z = data.target}
    refine ⟨hzi, ?_⟩
    simpa [NSRSFibreSkeleton.zeroFibre, NSRSFibreSkeleton.residual, sub_eq_zero] using hz

/-- Their physical bases remain pairwise disjoint after zero-fibre
restriction. -/
theorem pairwiseDisjoint_canonicalOwnedPhysicalBase
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : ZeroFibreAnchoredSliceAllocation data hclean) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ)
      (fun i => canonicalOwnedPhysicalBase data (A.ambientCell i)) := by
  intro i hi j hj hij
  exact (A.ambient_pairwise_disjoint hij).mono (by
    intro z hz
    exact hz.1) (by
    intro z hz
    exact hz.1)

/-- Replacing each physical base by its certified actual-zero-slice image
reassembles the literal zero fibre exactly. -/
theorem iUnion_actualZeroSlice_image_eq_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : ZeroFibreAnchoredSliceAllocation data hclean) :
    ⋃ i, actualZeroSlice data hclean (A.center i : NSRSAmbient d) '' A.tangentCell i =
      data.zeroFibre := by
  ext z
  constructor
  · intro hzUnion
    rcases Set.mem_iUnion.mp hzUnion with ⟨i, hz⟩
    rw [A.slice_image_eq i] at hz
    rw [← canonicalOwnedPhysicalBase_eq_inter_zeroFibre data] at hz
    have hbase : z ∈ ⋃ i, canonicalOwnedPhysicalBase data (A.ambientCell i) :=
      Set.mem_iUnion.mpr ⟨i, hz⟩
    rw [iUnion_canonicalOwnedPhysicalBase_eq_zeroFibre data hclean A] at hbase
    exact hbase
  · intro hz
    have hbase : z ∈ ⋃ i, canonicalOwnedPhysicalBase data (A.ambientCell i) := by
      rw [iUnion_canonicalOwnedPhysicalBase_eq_zeroFibre data hclean A]
      exact hz
    rcases Set.mem_iUnion.mp hbase with ⟨i, hzi⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [A.slice_image_eq i]
    rw [← canonicalOwnedPhysicalBase_eq_inter_zeroFibre data]
    exact hzi

end
end VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923

#print axioms VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923.iUnion_canonicalOwnedPhysicalBase_eq_zeroFibre
#print axioms VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923.pairwiseDisjoint_canonicalOwnedPhysicalBase
#print axioms VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923.iUnion_actualZeroSlice_image_eq_zeroFibre
