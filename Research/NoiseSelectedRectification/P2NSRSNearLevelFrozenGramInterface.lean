import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation
import Research.NoiseSelectedRectification.P2NSRSFrozenGramProjection

/-!
# Finite normal-Gram control on the actual near-level physical allocation

The N2 physical allocation is already a countable, Borel, disjoint family of
canonical sources.  Its source definition deliberately hides the particular
canonical stratum point selected for each near-level point.  That is harmless
for coverage, but it would prevent the N1 finite-head normal-Gram theorem from
being applied to the *same* allocation.

This interface exposes only that already-selected canonical index, its literal
stratum label, base point, and derivative-derived ambientization.  No chart,
radius, envelope, or finite head is chosen here.  A caller supplies a finite
set of existing allocation indices; the common radius is then exactly the
`Finset.inf'` radius derived by `P2NSRSFrozenGramProjection`.
-/

namespace VPSP.P2NSRSNearLevelFrozenGramInterface

open Set
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSFixedNormalGram
open VPSP.P2NSRSFrozenGramProjection
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- The canonical source index already used by allocation source `n`.  The
proof passed to `chosenCanonicalSourceIndex` is exactly the near-level
nonescape implication used in the allocation construction. -/
noncomputable def nearLevelCanonicalAllocationIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    CanonicalSourceIndex data :=
  chosenCanonicalSourceIndex data hclean howner
    (nearLevelCanonicalAllocationCenters data hclean howner hnonescape hne n)
    ((Classical.choose_spec hnonescape).2 _
      (nearLevelCanonicalAllocationCenters data hclean howner hnonescape hne n).property)

/-- The literal stratum label of the pre-existing canonical source used by an
allocation index. -/
noncomputable def nearLevelCanonicalAllocationLabel
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : ι :=
  (nearLevelCanonicalAllocationIndex data hclean howner hnonescape hne n).1

/-- The literal stratum base point of the pre-existing canonical source used
by an allocation index. -/
noncomputable def nearLevelCanonicalAllocationBase
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    data.stratum (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n) :=
  (nearLevelCanonicalAllocationIndex data hclean howner hnonescape hne n).2

/-- The derivative-derived ambient coordinate of that exact allocation base.
It is the existing canonical coordinate, not an auxiliary finite-head choice.
-/
noncomputable def nearLevelCanonicalAllocationTargetToAmbient
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    ((fderiv ℝ data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.range ×
      (fderiv ℝ
        (derivativeRangeResidual data.forward
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker) ≃L[ℝ]
        NSRSAmbient d :=
  canonicalTargetToAmbient data hclean
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)

/-- The allocation source is definitionally the source attached to the
exported canonical index.  This certifies that the bridge does not silently
replace the N2 physical allocation by a new cover. -/
theorem nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n =
      canonicalSourceOfIndex data hclean howner
        (nearLevelCanonicalAllocationIndex data hclean howner hnonescape hne n) := by
  rfl

/-- Each actual disjoint physical allocation cell remains inside the exact
canonical source whose base is exported above.  Disjointification removes
overlap only; it never changes the underlying local chart. -/
theorem nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆
      canonicalSourceOfIndex data hclean howner
        (nearLevelCanonicalAllocationIndex data hclean howner hnonescape hne n) := by
  intro z hz
  change z ∈ nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n \
    ⋃ k ∈ (Finset.range n : Set ℕ),
      nearLevelCanonicalAllocationSource data hclean howner hnonescape hne k at hz
  rw [← nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex
    data hclean howner hnonescape hne n]
  exact hz.1

/-- On its literal zero slice, an allocated near-level cell has exactly the
stratum label carried by the canonical source that generated it.  This is the
ownership statement needed before a future area/coarea argument may charge a
physical cell to a stratum mass: it does not assign any mass or assert that
off-fibre points belong to that stratum. -/
theorem forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) {z : NSRSAmbient d}
    (hz : z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) :
    data.forward z = data.target ↔
      z ∈ data.stratum (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n) := by
  have hsource := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    data hclean howner hnonescape hne n hz
  change z ∈ canonicalOwnedCellSource data hclean howner
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) at hsource
  exact canonicalOwnedCellSource_recognizes_stratum data hclean howner
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) hsource

/-- The labelled zero slice attached to one promoted physical allocation cell.
The label is derived from the cell's already-selected canonical source. -/
noncomputable def nearLevelCanonicalAllocatedStratumSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : Set (NSRSAmbient d) :=
  nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
    data.stratum (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)

/-- The labelled physical slice is Borel.  This combines the existing Borel
allocation cell with the literal stratum measurability; no rectifiability or
Hausdorff mass identity is smuggled into the statement. -/
theorem measurableSet_nearLevelCanonicalAllocatedStratumSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet
      (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n) := by
  exact (measurableSet_nearLevelCanonicalAllocatedCell
    data hclean howner hnonescape hne n).inter
      (data.stratum_measurable _)

/-- The zero slice of an allocated near-level cell is exactly its intersection
with the one literal stratum label carried by that cell. -/
theorem nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩ data.zeroFibre =
      nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n := by
  change nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩ data.zeroFibre =
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      data.stratum (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
  ext z
  constructor
  · rintro ⟨hzcell, hzero⟩
    refine ⟨hzcell, ?_⟩
    apply (forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n hzcell).mp
    change data.residual z = 0 at hzero
    exact sub_eq_zero.mp hzero
  · rintro ⟨hzcell, hstratum⟩
    refine ⟨hzcell, ?_⟩
    change data.residual z = 0
    apply sub_eq_zero.mpr
    exact (forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n hzcell).mpr hstratum

/-- The promoted physical allocation yields a single countable labelled
decomposition of the literal zero fibre.  The cells are the pre-existing N2
disjoint cells; this theorem adds no new atlas.  It is the correct structural
input for a later coarea argument to group physical slice integrals by their
literal stratum masses. -/
theorem zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    data.zeroFibre = ⋃ n,
      nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n := by
  ext z
  constructor
  · intro hzero
    have hregion := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hzero
    change z ∈ ⋃ n,
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n at hregion
    rcases Set.mem_iUnion.1 hregion with ⟨n, hcell⟩
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
      data hclean howner hnonescape hne n]
    exact ⟨hcell, hzero⟩
  · intro hslices
    rcases Set.mem_iUnion.1 hslices with ⟨n, hslice⟩
    have hzero_slice : z ∈
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩ data.zeroFibre := by
      rw [nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
        data hclean howner hnonescape hne n]
      exact hslice
    exact hzero_slice.2

/-- The labelled zero slices inherit disjointness from the single promoted
physical allocation.  This is a genuine partition property, not a
stratumwise cover chosen afterwards. -/
theorem pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne)) := by
  intro i j hij
  have hcells := pairwiseDisjoint_nearLevelCanonicalAllocatedCell
    data hclean howner hnonescape hne hij
  exact hcells.mono (inter_subset_left) (inter_subset_left)

/-- The literal labelled zero-slice union for one finite physical head.  The
head is caller-selected (later by the one intrinsic budget); this definition
does not select, weight, or reorder any cells. -/
noncomputable def nearLevelCanonicalAllocatedStratumHead
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (head : Finset ℕ) : Set (NSRSAmbient d) :=
  ⋃ n ∈ head, nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n

/-- A finite physical head has a Borel labelled zero-slice domain. -/
theorem measurableSet_nearLevelCanonicalAllocatedStratumHead
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (head : Finset ℕ) :
    MeasurableSet
      (nearLevelCanonicalAllocatedStratumHead data hclean howner hnonescape hne head) := by
  exact Finset.measurableSet_biUnion head fun n _ =>
    measurableSet_nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n

/-- Every finite labelled physical head is a subset of the actual zero fibre.
This leaves tail control open, but it gives the future compact-head area
calculation its exact physical support. -/
theorem nearLevelCanonicalAllocatedStratumHead_subset_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (head : Finset ℕ) :
    nearLevelCanonicalAllocatedStratumHead data hclean howner hnonescape hne head ⊆ data.zeroFibre := by
  intro z hz
  change z ∈ ⋃ n ∈ head,
    nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n at hz
  rcases Set.mem_iUnion.1 hz with ⟨n, hz⟩
  rcases Set.mem_iUnion.1 hz with ⟨_, hslice⟩
  rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
    data hclean howner hnonescape hne n] at hslice
  exact hslice.2

/-- A finite head of the actual near-level allocation has the same derived
common reciprocal-Gram control as any finite selected family.  The theorem
does not claim that the allocation cells themselves are tangent slices; it
controls the true zero-normal slice based at the canonical source that already
generated each physical cell. -/
theorem exists_common_pos_radius_nearLevelAllocation_head_liveNormalGramFactor
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset ℕ) (hhead : head.Nonempty)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ n ∈ head, ∀ u ∈ Metric.ball
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).2 r,
      let x := (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
      let chart := rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x
      let z := chart.symm ((chart x).1, u)
      fixedNormalGramFactor data.forward x z / (1 + delta) <
        VPSP.P1RectangularNormalGram.normalGramFactor
          (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalRestriction data.forward z) ∧
      VPSP.P1RectangularNormalGram.normalGramFactor
          (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalRestriction data.forward z) <
        fixedNormalGramFactor data.forward x z / (1 - delta) := by
  simpa only using
    (exists_common_pos_radius_owned_liveNormalGramFactor_between_fixedNormalGramFactor_ball
      data hclean howner
      (fun n => (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)
      (fun n => (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n).property)
      (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne)
      head hhead delta hdelta hdelta_lt_one)

end

end VPSP.P2NSRSNearLevelFrozenGramInterface

#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.nearLevelCanonicalAllocatedStratumSlice
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.measurableSet_nearLevelCanonicalAllocatedStratumSlice
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.nearLevelCanonicalAllocatedStratumHead
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.measurableSet_nearLevelCanonicalAllocatedStratumHead
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.nearLevelCanonicalAllocatedStratumHead_subset_zeroFibre
#print axioms VPSP.P2NSRSNearLevelFrozenGramInterface.exists_common_pos_radius_nearLevelAllocation_head_liveNormalGramFactor
