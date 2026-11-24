import Research.NoiseSelectedRectification.P2G1_2PhysicalTubeReassemblySufficient

/-!
# Finite cross-cell physical-base redistribution

This is the finite sufficient condition that bypasses the failed own-trace
charge.  Each physical piece is assigned to an arbitrary base owner; its
coordinate section must lie in a normal window times an explicitly allocated
base portion.  The base portions charged to one owner are required to have
total weighted mass at most that owner's charge.

The theorem aggregates these literal hypotheses.  It does not derive the
assignment, the product containments, or the per-owner base-budget bound from
least-index disjointification.
-/

namespace VPSP.P2CrossCellPhysicalBaseRedistributionSufficient

open MeasureTheory Set
open scoped BigOperators ENNReal
open VPSP.P2G1_2PhysicalTubeReassemblySufficient

noncomputable section

/-- Finite cross-cell redistribution gives one physical union bound without
charging a piece to its own zero trace.  `owner` may identify a different
base cell for every physical piece. -/
theorem lintegralOn_finite_crossCellRedistributedPieces_le_ownerCharges
    {A T I J : Type*} [MeasurableSpace A] [MeasurableSpace T]
    [DecidableEq I] [DecidableEq J]
    {mu : Measure A} {nu : Measure T} [SFinite mu] [SFinite nu]
    (head : Finset I) (piece : I → Set (A × T))
    (normalWindow : Set A) (basePortion : I → Set T) (owner : I → J)
    (hpiece_measurable : ∀ i ∈ head, MeasurableSet (piece i))
    (hpiece_disjoint : (head : Set I).PairwiseDisjoint piece)
    (hsection : ∀ i ∈ head, piece i ⊆ normalWindow ×ˢ basePortion i)
    (hnormalWindow : MeasurableSet normalWindow)
    (hbasePortion : ∀ i ∈ head, MeasurableSet (basePortion i))
    (weight : A × T → ℝ≥0∞) (normalEnvelope : A → ℝ≥0∞)
    (baseWeight : T → ℝ≥0∞)
    (henvelope : ∀ i ∈ head, ∀ p ∈ normalWindow ×ˢ basePortion i,
      weight p ≤ normalEnvelope p.1 * baseWeight p.2)
    (hnormal_measurable : Measurable normalEnvelope)
    (hbase_measurable : Measurable baseWeight)
    (normalCharge : ℝ≥0∞)
    (hnormalCharge : (∫⁻ a in normalWindow, normalEnvelope a ∂mu) ≤ normalCharge)
    (ownerCharge : J → ℝ≥0∞)
    (howner_base_budget : ∀ j ∈ head.image owner,
      (∑ i ∈ head.filter (fun i => owner i = j),
        ∫⁻ t in basePortion i, baseWeight t ∂nu) ≤ ownerCharge j) :
    ∫⁻ p in ⋃ i ∈ head, piece i, weight p ∂(mu.prod nu) ≤
      normalCharge * ∑ j ∈ head.image owner, ownerCharge j := by
  let normalMass : ℝ≥0∞ := ∫⁻ a in normalWindow, normalEnvelope a ∂mu
  let baseMass : I → ℝ≥0∞ := fun i =>
    ∫⁻ t in basePortion i, baseWeight t ∂nu
  have hlocal : ∫⁻ p in ⋃ i ∈ head, piece i, weight p ∂(mu.prod nu) ≤
      ∑ i ∈ head, normalMass * baseMass i := by
    simpa only [normalMass, baseMass] using
      lintegralOn_finite_physicalPieces_le_sum_sectionBudgets
        head piece (fun _ => normalWindow) basePortion hpiece_measurable hpiece_disjoint
        hsection (fun _ _ => hnormalWindow) hbasePortion weight
        (fun _ => normalEnvelope) (fun _ => baseWeight) henvelope
        (fun _ _ => hnormal_measurable) (fun _ _ => hbase_measurable)
  calc
    ∫⁻ p in ⋃ i ∈ head, piece i, weight p ∂(mu.prod nu) ≤
        ∑ i ∈ head, normalMass * baseMass i := hlocal
    _ ≤ ∑ i ∈ head, normalCharge * baseMass i := by
      exact Finset.sum_le_sum fun i hi => mul_le_mul_right' hnormalCharge (baseMass i)
    _ = normalCharge * ∑ i ∈ head, baseMass i := by
      rw [Finset.mul_sum]
    _ = normalCharge * ∑ j ∈ head.image owner,
        ∑ i ∈ head.filter (fun i => owner i = j), baseMass i := by
      congr 1
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun i hi => Finset.mem_image_of_mem owner hi) baseMass
    _ ≤ normalCharge * ∑ j ∈ head.image owner, ownerCharge j := by
      exact mul_le_mul_left' (Finset.sum_le_sum fun j hj => howner_base_budget j hj) normalCharge

end

end VPSP.P2CrossCellPhysicalBaseRedistributionSufficient

#print axioms
  VPSP.P2CrossCellPhysicalBaseRedistributionSufficient.lintegralOn_finite_crossCellRedistributedPieces_le_ownerCharges
