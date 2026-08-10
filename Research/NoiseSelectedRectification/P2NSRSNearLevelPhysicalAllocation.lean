import Research.NoiseSelectedRectification.P2NSRSCanonicalPhysicalRegion
import Mathlib.Topology.Compactness.Lindelof

/-!
# Near-level-preserving canonical physical allocation for NSR-S

An allocation selected only from the zero fibre may omit arbitrarily nearby
points, so it cannot inherit a residual gap on its complement.  This module
repairs that exact issue.  Starting from the raw geometric nonescape condition,
it applies Lindelöf to the *whole near-level set*, chooses only already-derived
canonical COV sources, and disjointifies the resulting countable family.

Consequently, the promoted Borel allocation covers the same near-level set as
the raw geometric envelope.  The residual barrier outside it is therefore a
derived theorem, not an additional posterior or allocation assumption.
-/

namespace VPSP.P2NSRSNearLevelPhysicalAllocation

open Filter Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

/-- The literal residual near-level set at a given positive level. -/
def residualNearLevelSet
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (level : ℝ) : Set (NSRSAmbient d) :=
  {x | ‖data.residual x‖ < level}

/-- An index for one existing canonical source.  It consists only of a
literal stratum label and one of its points; it is not an added atlas field.
-/
abbrev CanonicalSourceIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :=
  Σ alpha : ι, data.stratum alpha

noncomputable def canonicalSourceOfIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) : Set (NSRSAmbient d) :=
  canonicalOwnedCellSource data hclean howner i.1 i.2

noncomputable def chosenCanonicalSourceIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (z : NSRSAmbient d)
    (hz : z ∈ canonicalPhysicalRegion data hclean howner) :
    CanonicalSourceIndex data :=
  Classical.choose (show ∃ i : CanonicalSourceIndex data,
    z ∈ canonicalSourceOfIndex data hclean howner i by
    rcases Set.mem_iUnion.1 hz with ⟨alpha, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨x, hzx⟩
    refine ⟨⟨alpha, x⟩, ?_⟩
    exact hzx)

theorem mem_canonicalSourceOf_chosenCanonicalSourceIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (z : NSRSAmbient d)
    (hz : z ∈ canonicalPhysicalRegion data hclean howner) :
    z ∈ canonicalSourceOfIndex data hclean howner
      (chosenCanonicalSourceIndex data hclean howner z hz) :=
  Classical.choose_spec (show ∃ i : CanonicalSourceIndex data,
    z ∈ canonicalSourceOfIndex data hclean howner i by
    rcases Set.mem_iUnion.1 hz with ⟨alpha, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨x, hzx⟩
    refine ⟨⟨alpha, x⟩, ?_⟩
    exact hzx)

theorem isOpen_canonicalSourceOfIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) :
    IsOpen (canonicalSourceOfIndex data hclean howner i) :=
  canonicalOwnedCellSource_isOpen data hclean howner i.1 i.2

/-- Each canonical source selected from a raw envelope lies in that envelope. -/
theorem canonicalSourceOfIndex_subset_canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) :
    canonicalSourceOfIndex data hclean howner i ⊆ canonicalPhysicalRegion data hclean howner := by
  intro z hz
  refine Set.mem_iUnion.2 ⟨i.1, ?_⟩
  refine Set.mem_iUnion.2 ⟨i.2, ?_⟩
  exact hz

/-- The source chosen for a near-level point from the raw geometric
nonescape implication. -/
noncomputable def nearLevelCanonicalSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (z : residualNearLevelSet data (Classical.choose hnonescape)) :
    Set (NSRSAmbient d) :=
  canonicalSourceOfIndex data hclean howner
    (chosenCanonicalSourceIndex data hclean howner z
      ((Classical.choose_spec hnonescape).2 z z.property))

theorem isOpen_nearLevelCanonicalSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (z : residualNearLevelSet data (Classical.choose hnonescape)) :
    IsOpen (nearLevelCanonicalSource data hclean howner hnonescape z) :=
  isOpen_canonicalSourceOfIndex data hclean howner _

theorem mem_nearLevelCanonicalSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (z : residualNearLevelSet data (Classical.choose hnonescape)) :
    (z : NSRSAmbient d) ∈ nearLevelCanonicalSource data hclean howner hnonescape z :=
  mem_canonicalSourceOf_chosenCanonicalSourceIndex data hclean howner z
    ((Classical.choose_spec hnonescape).2 z z.property)

/-- Lindelöf on the complete near-level set, not merely its zero fibre. -/
theorem exists_countable_nearLevel_canonical_cover
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner) :
    ∃ C : Set (residualNearLevelSet data (Classical.choose hnonescape)), C.Countable ∧
      residualNearLevelSet data (Classical.choose hnonescape) ⊆
        ⋃ z ∈ C, nearLevelCanonicalSource data hclean howner hnonescape z := by
  apply (HereditarilyLindelofSpace.isLindelof
    (residualNearLevelSet data (Classical.choose hnonescape))).elim_countable_subcover
  · intro z
    exact isOpen_nearLevelCanonicalSource data hclean howner hnonescape z
  · intro z hz
    refine Set.mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩
    exact mem_nearLevelCanonicalSource data hclean howner hnonescape ⟨z, hz⟩

/-- One countable disjoint allocation of the entire near-level set.  The
nonempty zero-fibre premise supplies a real center for enumerating the chosen
countable subcover. -/
theorem exists_enumerated_disjoint_nearLevelCanonicalAllocation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    ∃ centers : ℕ → residualNearLevelSet data (Classical.choose hnonescape),
      let U : ℕ → Set (NSRSAmbient d) :=
        fun n => nearLevelCanonicalSource data hclean howner hnonescape (centers n)
      (∀ n, IsOpen (U n)) ∧
      (∀ n, MeasurableSet (disjointifyCover U n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
      residualNearLevelSet data (Classical.choose hnonescape) ⊆ ⋃ n, disjointifyCover U n ∧
      (∀ n, disjointifyCover U n ⊆ canonicalPhysicalRegion data hclean howner) := by
  rcases exists_countable_nearLevel_canonical_cover data hclean howner hnonescape with
    ⟨C, hC, hcover⟩
  have hCne : C.Nonempty := by
    rcases hne with ⟨z, hz⟩
    have hzsmall : z ∈ residualNearLevelSet data (Classical.choose hnonescape) := by
      change ‖data.residual z‖ < Classical.choose hnonescape
      rw [hz]
      simpa using (Classical.choose_spec hnonescape).1
    rcases Set.mem_iUnion.1 (hcover hzsmall) with ⟨x, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hxC, _⟩
    exact ⟨x, hxC⟩
  rcases hC.exists_surjective hCne with ⟨f, hsurj⟩
  let centers : ℕ → residualNearLevelSet data (Classical.choose hnonescape) :=
    fun n => (f n : residualNearLevelSet data (Classical.choose hnonescape))
  let U : ℕ → Set (NSRSAmbient d) :=
    fun n => nearLevelCanonicalSource data hclean howner hnonescape (centers n)
  refine ⟨centers, ?_, ?_, pairwiseDisjoint_disjointifyCover U, ?_, ?_⟩
  · intro n
    exact isOpen_nearLevelCanonicalSource data hclean howner hnonescape (centers n)
  · intro n
    apply measurableSet_disjointifyCover
    intro k
    exact (isOpen_nearLevelCanonicalSource data hclean howner hnonescape (centers k)).measurableSet
  · intro z hz
    rcases Set.mem_iUnion.1 (hcover hz) with ⟨x, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hxC, hzx⟩
    obtain ⟨n, hn⟩ := hsurj ⟨x, hxC⟩
    have hcenter : centers n = x := by
      simpa only [centers] using congrArg Subtype.val hn
    have hU : z ∈ U n := by simpa [U, hcenter] using hzx
    rw [iUnion_disjointifyCover_eq]
    exact Set.mem_iUnion.2 ⟨n, hU⟩
  · intro n z hz
    exact canonicalSourceOfIndex_subset_canonicalPhysicalRegion data hclean howner _ hz.1

/-- The deterministically chosen near-level allocation centers. -/
noncomputable def nearLevelCanonicalAllocationCenters
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    ℕ → residualNearLevelSet data (Classical.choose hnonescape) :=
  Classical.choose (exists_enumerated_disjoint_nearLevelCanonicalAllocation
    data hclean howner hnonescape hne)

noncomputable def nearLevelCanonicalAllocationSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : Set (NSRSAmbient d) :=
  nearLevelCanonicalSource data hclean howner hnonescape
    (nearLevelCanonicalAllocationCenters data hclean howner hnonescape hne n)

noncomputable def nearLevelCanonicalAllocatedCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : Set (NSRSAmbient d) :=
  disjointifyCover
    (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne) n

/-- The promoted N2 physical region.  It is a countable Borel allocation
covering the full near-level set at the derived nonescape level. -/
noncomputable def nearLevelCanonicalAllocatedRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) : Set (NSRSAmbient d) :=
  ⋃ n, nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n

private theorem nearLevelCanonicalAllocation_spec
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    let U : ℕ → Set (NSRSAmbient d) :=
      fun n => nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n
    (∀ n, IsOpen (U n)) ∧
      (∀ n, MeasurableSet (disjointifyCover U n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
      residualNearLevelSet data (Classical.choose hnonescape) ⊆ ⋃ n, disjointifyCover U n ∧
      (∀ n, disjointifyCover U n ⊆ canonicalPhysicalRegion data hclean howner) := by
  exact Classical.choose_spec (exists_enumerated_disjoint_nearLevelCanonicalAllocation
    data hclean howner hnonescape hne)

theorem measurableSet_nearLevelCanonicalAllocatedCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) := by
  have hspec := nearLevelCanonicalAllocation_spec data hclean howner hnonescape hne
  exact hspec.2.1 n

theorem pairwiseDisjoint_nearLevelCanonicalAllocatedCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)) := by
  have hspec := nearLevelCanonicalAllocation_spec data hclean howner hnonescape hne
  exact hspec.2.2.1

theorem residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    residualNearLevelSet data (Classical.choose hnonescape) ⊆
      nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne := by
  have hspec := nearLevelCanonicalAllocation_spec data hclean howner hnonescape hne
  exact hspec.2.2.2.1

/-- The promoted near-level allocation contains the exact zero fibre as well
as its residual neighbourhood.  This is the interface needed later when the
same physical partition is used both for a fibre-side normal calculation and
for the genuine finite-noise posterior.  It is derived from the positive
F-side nonescape level; no second zero-fibre allocation is chosen. -/
theorem zeroFibre_subset_nearLevelCanonicalAllocatedRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    data.zeroFibre ⊆ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne := by
  intro x hx
  apply residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne
  change ‖data.residual x‖ < Classical.choose hnonescape
  change data.residual x = 0 at hx
  rw [hx]
  simpa using (Classical.choose_spec hnonescape).1

theorem measurableSet_nearLevelCanonicalAllocatedRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    MeasurableSet (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne) := by
  exact MeasurableSet.iUnion fun n =>
    measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n

theorem nearLevelCanonicalAllocatedRegion_subset_canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ⊆
      canonicalPhysicalRegion data hclean howner := by
  intro z hz
  rcases Set.mem_iUnion.1 hz with ⟨n, hn⟩
  have hspec := nearLevelCanonicalAllocation_spec data hclean howner hnonescape hne
  exact hspec.2.2.2.2 n hn

/-- The complement of the promoted measurable region has the same residual
barrier as the raw nonescape level because the promoted allocation covers the
entire corresponding near-level set. -/
theorem residual_norm_lower_bound_outside_nearLevelCanonicalAllocatedRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) {x : NSRSAmbient d}
    (hx : x ∉ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne) :
    Classical.choose hnonescape ≤ ‖data.residual x‖ := by
  apply le_of_not_gt
  intro hsmall
  apply hx
  exact residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne hsmall

theorem residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) {x : NSRSAmbient d}
    (hx : x ∉ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne) :
    Classical.choose hnonescape ^ 2 ≤ ‖data.residual x‖ ^ 2 := by
  exact (sq_le_sq₀ (Classical.choose_spec hnonescape).1.le (norm_nonneg _)).mpr
    (residual_norm_lower_bound_outside_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hx)

end

end VPSP.P2NSRSNearLevelPhysicalAllocation

#print axioms VPSP.P2NSRSNearLevelPhysicalAllocation.exists_countable_nearLevel_canonical_cover
#print axioms VPSP.P2NSRSNearLevelPhysicalAllocation.exists_enumerated_disjoint_nearLevelCanonicalAllocation
#print axioms VPSP.P2NSRSNearLevelPhysicalAllocation.measurableSet_nearLevelCanonicalAllocatedRegion
#print axioms VPSP.P2NSRSNearLevelPhysicalAllocation.zeroFibre_subset_nearLevelCanonicalAllocatedRegion
#print axioms VPSP.P2NSRSNearLevelPhysicalAllocation.residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
