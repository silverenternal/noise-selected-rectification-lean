import Research.NoiseSelectedRectification.N2SelectedCellClosureTraceOccupancy20260927
import Mathlib.Topology.MetricSpace.Thickening

/-! The actual canonical selected-cell closure zero trace can lose ownership
only to an earlier allocated cell or to its own open source frontier. This
is a structural F-side incidence lemma, not a quantitative owner-G_q charge.
-/

namespace VPSP.N2CanonicalSelectedBoundaryOwner20260927

open Set Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2SelectedCellClosureTraceOccupancy20260927

noncomputable section

/-- Least-index disjointification assigns every point removed from source
`n` to a strictly earlier allocated cell. -/
theorem exists_earlier_disjointified_owner_of_source_not_cell
    {X : Type*} (U : ℕ → Set X) (n : ℕ) {z : X}
    (hzU : z ∈ U n) (hzNot : z ∉ disjointifyCover U n) :
    ∃ k < n, z ∈ disjointifyCover U k := by
  classical
  have hprev : z ∈ ⋃ k ∈ (Finset.range n : Set ℕ), U k := by
    by_contra h
    exact hzNot ⟨hzU, h⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hprev
  obtain ⟨hjlt, hjU⟩ := Set.mem_iUnion.mp hj
  have hjlt' : j < n := Finset.mem_range.mp hjlt
  let p : ℕ → Prop := fun k => z ∈ U k
  have hp : ∃ k, p k := ⟨j, hjU⟩
  let k := Nat.find hp
  have hkU : z ∈ U k := Nat.find_spec hp
  have hklt : k < n := lt_of_le_of_lt (Nat.find_min' hp hjU) hjlt'
  refine ⟨k, hklt, hkU, ?_⟩
  intro hprevK
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hprevK
  obtain ⟨hilt, hiU⟩ := Set.mem_iUnion.mp hi
  have hle : k ≤ i := Nat.find_min' hp hiU
  exact (not_lt_of_ge hle) (Finset.mem_range.mp hilt)

/-- On the original canonical selected allocation, every lost closure-zero
point is either on the current source frontier or belongs to an earlier
allocated physical zero cell. -/
theorem actualSelected_closureZeroTrace_boundary_or_earlierOwner
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    closure (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) ∩
      data.zeroFibre ⊆
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
        data.zeroFibre) ∪
      (frontier (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n) ∩
        data.zeroFibre) ∪
      ⋃ k ∈ (Finset.range n : Set ℕ),
        (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
          data.zeroFibre) := by
  let U := nearLevelCanonicalAllocationSource data hclean howner hnonescape hne
  let S := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
  have hsub : S n ⊆ U n := by
    intro z hz
    exact hz.1
  have hclosed : closure (S n) ⊆ closure (U n) := closure_mono hsub
  have hopen : IsOpen (U n) := by
    exact isOpen_nearLevelCanonicalSource data hclean howner hnonescape
      (nearLevelCanonicalAllocationCenters data hclean howner hnonescape hne n)
  intro z hz
  change z ∈ closure (S n) ∩ data.zeroFibre at hz
  by_cases hSn : z ∈ S n
  · exact Or.inl (Or.inl ⟨hSn, hz.2⟩)
  by_cases hUn : z ∈ U n
  · obtain ⟨k, hk, hkcell⟩ :=
      exists_earlier_disjointified_owner_of_source_not_cell U n hUn hSn
    refine Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hk, ?_⟩⟩)
    exact ⟨hkcell, hz.2⟩
  · have hfrontier : z ∈ frontier (U n) := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hclosed hz.1, hUn⟩
    exact Or.inl (Or.inr ⟨hfrontier, hz.2⟩)

/-- The explicit physical incidence set consisting of the current allocated
zero section, its own source-frontier zero trace, and all earlier allocated
zero sections. -/
def selectedBoundaryOwnerZeroTrace
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : Set (NSRSAmbient d) :=
  (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
    data.zeroFibre) ∪
  (frontier (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n) ∩
    data.zeroFibre) ∪
  ⋃ k ∈ (Finset.range n : Set ℕ),
    (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
      data.zeroFibre)

/-- A concrete finite-noise F-side occupancy consequence: sufficiently
low-residual points of the actual selected cell lie in any prescribed
physical thickening of its owner/frontier incidence set. The positive
threshold is still cell-dependent. -/
theorem exists_pos_actualSelectedCell_lowResidual_subset_boundaryOwnerThickening
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {radius : ℝ} (hradius : 0 < radius) :
    ∃ level : ℝ, 0 < level ∧
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
        residualNearLevelSet data level ⊆
          Metric.thickening radius
            (selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n) := by
  let T := selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n
  have htrace : data.zeroFibre ∩
      closure (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) ⊆
      Metric.thickening radius T := by
    intro z hz
    apply Metric.self_subset_thickening hradius T
    exact actualSelected_closureZeroTrace_boundary_or_earlierOwner
      data hclean howner hnonescape hne n ⟨hz.2, hz.1⟩
  exact exists_pos_actualSelectedCell_lowResidual_subset_open_closureTrace
    data hclean howner hnonescape hne n _ Metric.isOpen_thickening htrace

/-- The preceding physical incidence set also gives an explicit fixed-cell
Gaussian suppression region. It does not supply a uniform threshold across
all allocation indices. -/
theorem exists_pos_actualSelectedCell_off_boundaryOwnerThickening_gaussian_bound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {radius : ℝ} (hradius : 0 < radius) :
    ∃ level : ℝ, 0 < level ∧
      ∀ epsilon : ℝ, 0 < epsilon → ∀ z ∈
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n \
          Metric.thickening radius
            (selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n),
        VPSP.P2NSRSCanonicalComplementSuppression.residualGaussianLikelihood
          data epsilon z ≤ Real.exp (-(level ^ 2 / (2 * epsilon ^ 2))) := by
  let T := selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n
  have htrace : data.zeroFibre ∩
      closure (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) ⊆
      Metric.thickening radius T := by
    intro z hz
    apply Metric.self_subset_thickening hradius T
    exact actualSelected_closureZeroTrace_boundary_or_earlierOwner
      data hclean howner hnonescape hne n ⟨hz.2, hz.1⟩
  exact exists_pos_actualSelectedCell_off_closureTrace_gaussian_bound
    data hclean howner hnonescape hne n _ Metric.isOpen_thickening htrace

end
end VPSP.N2CanonicalSelectedBoundaryOwner20260927

#print axioms VPSP.N2CanonicalSelectedBoundaryOwner20260927.exists_earlier_disjointified_owner_of_source_not_cell
#print axioms VPSP.N2CanonicalSelectedBoundaryOwner20260927.actualSelected_closureZeroTrace_boundary_or_earlierOwner
#print axioms VPSP.N2CanonicalSelectedBoundaryOwner20260927.exists_pos_actualSelectedCell_lowResidual_subset_boundaryOwnerThickening
#print axioms VPSP.N2CanonicalSelectedBoundaryOwner20260927.exists_pos_actualSelectedCell_off_boundaryOwnerThickening_gaussian_bound
