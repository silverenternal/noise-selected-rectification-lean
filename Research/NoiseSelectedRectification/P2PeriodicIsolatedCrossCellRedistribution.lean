import Research.NoiseSelectedRectification.P2CrossCellPhysicalBaseRedistributionSufficient
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionPhysicalAllocation

/-!
# Explicit cross-cell redistribution for periodic isolated tubes

The periodic mixed-codimension allocation has a concrete family where the
cross-cell interface is derivable rather than postulated.  After swapping to
normal-first coordinates, every isolated physical cell is one common normal
window times its own horizontal interval.  Finite heads use the identity
owner assignment, which is measurable on this discrete finite index set and
has an exact ownerwise base budget.

This is deliberately scoped to the isolated periodic family.  It does not
turn least-index allocation into a general product-saturation principle.
-/

namespace VPSP.P2PeriodicIsolatedCrossCellRedistribution

open MeasureTheory Set
open scoped BigOperators ENNReal
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P2CrossCellPhysicalBaseRedistributionSufficient

noncomputable section

/-- The common normal window of every isolated periodic cell, in
normal-first coordinates. -/
def periodicIsolatedCommonNormalWindow : Set ℝ := Ioo (1 / 2 : ℝ) (3 / 2)

/-- The horizontal base portion of an enumerated isolated cell. -/
def periodicIsolatedBasePortion (i : ℕ) : Set ℝ :=
  Ioo (((periodicIsolatedIndex i : ℤ) : ℝ) - 1 / 4)
    (((periodicIsolatedIndex i : ℤ) : ℝ) + 1 / 4)

/-- The actual isolated cell written in normal-first coordinates. -/
def periodicIsolatedNormalFirstPiece (i : ℕ) : Set (ℝ × ℝ) :=
  periodicIsolatedCommonNormalWindow ×ˢ periodicIsolatedBasePortion i

/-- Swapping normal-first coordinates recovers the literal ambient isolated
cell from the periodic allocation. -/
theorem periodicIsolatedNormalFirstPiece_swap_image (i : ℕ) :
    (fun q : ℝ × ℝ => (q.2, q.1)) '' periodicIsolatedNormalFirstPiece i =
      periodicTubeCell 0 (i + 1) := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    change q.1 ∈ periodicIsolatedCommonNormalWindow ∧ q.2 ∈ periodicIsolatedBasePortion i at hq
    change q.2 ∈ periodicIsolatedBasePortion i ∧ q.1 ∈ periodicIsolatedCommonNormalWindow
    exact ⟨hq.2, hq.1⟩
  · intro hz
    refine ⟨(z.2, z.1), ?_, rfl⟩
    change z.1 ∈ periodicIsolatedBasePortion i ∧ z.2 ∈ periodicIsolatedCommonNormalWindow at hz
    change z.2 ∈ periodicIsolatedCommonNormalWindow ∧ z.1 ∈ periodicIsolatedBasePortion i
    exact ⟨hz.2, hz.1⟩

/-- The common normal-window/product containment is literal in this model. -/
theorem periodicIsolatedNormalFirstPiece_section (i : ℕ) :
    periodicIsolatedNormalFirstPiece i ⊆
      periodicIsolatedCommonNormalWindow ×ˢ periodicIsolatedBasePortion i := by
  intro q hq
  exact hq

theorem measurableSet_periodicIsolatedCommonNormalWindow :
    MeasurableSet periodicIsolatedCommonNormalWindow :=
  measurableSet_Ioo

theorem measurableSet_periodicIsolatedBasePortion (i : ℕ) :
    MeasurableSet (periodicIsolatedBasePortion i) :=
  measurableSet_Ioo

theorem measurableSet_periodicIsolatedNormalFirstPiece (i : ℕ) :
    MeasurableSet (periodicIsolatedNormalFirstPiece i) :=
  measurableSet_periodicIsolatedCommonNormalWindow.prod
    (measurableSet_periodicIsolatedBasePortion i)

/-- The normal-first pieces remain disjoint because coordinate swap is
injective and the original periodic physical allocation is disjoint. -/
theorem periodicIsolatedNormalFirstPiece_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint periodicIsolatedNormalFirstPiece) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro q hqi hqj
  have hi : (q.2, q.1) ∈ periodicTubeCell 0 (i + 1) := by
    change q.1 ∈ periodicIsolatedCommonNormalWindow ∧ q.2 ∈ periodicIsolatedBasePortion i at hqi
    change q.2 ∈ periodicIsolatedBasePortion i ∧ q.1 ∈ periodicIsolatedCommonNormalWindow
    exact ⟨hqi.2, hqi.1⟩
  have hj : (q.2, q.1) ∈ periodicTubeCell 0 (j + 1) := by
    change q.1 ∈ periodicIsolatedCommonNormalWindow ∧ q.2 ∈ periodicIsolatedBasePortion j at hqj
    change q.2 ∈ periodicIsolatedBasePortion j ∧ q.1 ∈ periodicIsolatedCommonNormalWindow
    exact ⟨hqj.2, hqj.1⟩
  have hne : i + 1 ≠ j + 1 := by
    intro h
    exact hij (Nat.succ.inj h)
  exact Set.disjoint_left.mp (periodicTubeCell_pairwise_disjoint 0 hne) hi hj

/-- Identity is a measurable owner selector for finite isolated heads. -/
theorem measurable_periodicIsolatedOwner : Measurable (fun i : ℕ => i) :=
  measurable_id

/-- With the identity owner assignment, every owner is charged exactly its
one literal base portion.  This derives the ownerwise budget needed by the
cross-cell aggregation interface. -/
theorem periodicIsolated_identity_ownerwise_base_budget
    (head : Finset ℕ) {nu : Measure ℝ} (baseWeight : ℝ → ℝ≥0∞) :
    ∀ j ∈ head.image (fun i : ℕ => i),
      (∑ i ∈ head.filter (fun i => i = j),
        ∫⁻ t in periodicIsolatedBasePortion i, baseWeight t ∂nu) ≤
        ∫⁻ t in periodicIsolatedBasePortion j, baseWeight t ∂nu := by
  intro j hj
  have hjhead : j ∈ head := by simpa using hj
  have hfilter : head.filter (fun i => i = j) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hi
      exact hi.2
    · intro hi
      subst i
      exact ⟨hjhead, rfl⟩
  rw [hfilter, Finset.sum_singleton]

/-- A finite family of actual periodic isolated cells therefore meets all
geometric and budget hypotheses of cross-cell redistribution.  The remaining
pointwise envelope and normal-mass estimate are analytic inputs, stated
explicitly here. -/
theorem lintegralOn_finite_periodicIsolatedPieces_le_ownerCharges
    (head : Finset ℕ) {mu nu : Measure ℝ} [SFinite mu] [SFinite nu]
    (weight : ℝ × ℝ → ℝ≥0∞) (normalEnvelope baseWeight : ℝ → ℝ≥0∞)
    (henvelope : ∀ i ∈ head, ∀ q ∈ periodicIsolatedNormalFirstPiece i,
      weight q ≤ normalEnvelope q.1 * baseWeight q.2)
    (hnormal_measurable : Measurable normalEnvelope)
    (hbase_measurable : Measurable baseWeight)
    (normalCharge : ℝ≥0∞)
    (hnormalCharge : (∫⁻ a in periodicIsolatedCommonNormalWindow,
      normalEnvelope a ∂mu) ≤ normalCharge) :
    ∫⁻ q in ⋃ i ∈ head, periodicIsolatedNormalFirstPiece i, weight q ∂(mu.prod nu) ≤
      normalCharge * ∑ j ∈ head,
        ∫⁻ t in periodicIsolatedBasePortion j, baseWeight t ∂nu := by
  simpa using
    lintegralOn_finite_crossCellRedistributedPieces_le_ownerCharges
      head periodicIsolatedNormalFirstPiece periodicIsolatedCommonNormalWindow
      periodicIsolatedBasePortion (fun i : ℕ => i)
      (fun i hi => measurableSet_periodicIsolatedNormalFirstPiece i)
      (by
        intro i hi j hj hij
        exact periodicIsolatedNormalFirstPiece_pairwise_disjoint hij)
      (fun i hi => periodicIsolatedNormalFirstPiece_section i)
      measurableSet_periodicIsolatedCommonNormalWindow
      (fun i hi => measurableSet_periodicIsolatedBasePortion i)
      weight normalEnvelope baseWeight henvelope hnormal_measurable hbase_measurable
      normalCharge hnormalCharge
      (fun j => ∫⁻ t in periodicIsolatedBasePortion j, baseWeight t ∂nu)
      (periodicIsolated_identity_ownerwise_base_budget head baseWeight)

end
end VPSP.P2PeriodicIsolatedCrossCellRedistribution

#print axioms VPSP.P2PeriodicIsolatedCrossCellRedistribution.periodicIsolatedNormalFirstPiece_swap_image
#print axioms VPSP.P2PeriodicIsolatedCrossCellRedistribution.periodicIsolatedNormalFirstPiece_pairwise_disjoint
#print axioms VPSP.P2PeriodicIsolatedCrossCellRedistribution.periodicIsolated_identity_ownerwise_base_budget
#print axioms VPSP.P2PeriodicIsolatedCrossCellRedistribution.lintegralOn_finite_periodicIsolatedPieces_le_ownerCharges
