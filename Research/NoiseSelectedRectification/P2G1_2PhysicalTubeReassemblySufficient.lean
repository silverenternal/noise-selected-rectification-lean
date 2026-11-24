import Research.NoiseSelectedRectification.P2ProductSectionDomination
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Conditional G1-2 physical-tube reassembly bridge

This is a deliberately abstract sufficient-condition theorem.  A caller must
provide a measurable disjoint physical refinement, its incidence with the
physical-base charge, actual section bounds, and summability of the resulting
multiplicity-weighted charges.  The theorem only aggregates those data; it
does not derive any of them from clean-fibre geometry or from source windows.
-/

namespace VPSP.P2G1_2PhysicalTubeReassemblySufficient

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

/-- Finite-head aggregation of the existing product-section domination atom.
The sets `piece i` are the intended refined physical pieces.  The premise
`section_sub` is the unresolved G1-2 redistribution statement: each such
piece must actually lie in the selected normal window times its charged base
set.  Once that geometric incidence is supplied, this theorem derives the
finite aggregate budget rather than postulating it. -/
theorem lintegralOn_finite_physicalPieces_le_sum_sectionBudgets
    {A T I : Type*} [MeasurableSpace A] [MeasurableSpace T] [DecidableEq I]
    {mu : Measure A} {nu : Measure T} [SFinite mu] [SFinite nu]
    (head : Finset I) (piece : I → Set (A × T))
    (normalWindow : I → Set A) (baseSet : I → Set T)
    (hpiece_measurable : ∀ i ∈ head, MeasurableSet (piece i))
    (hpiece_disjoint : (head : Set I).PairwiseDisjoint piece)
    (section_sub : ∀ i ∈ head, piece i ⊆ normalWindow i ×ˢ baseSet i)
    (hnormalWindow : ∀ i ∈ head, MeasurableSet (normalWindow i))
    (hbaseSet : ∀ i ∈ head, MeasurableSet (baseSet i))
    (weight : A × T → ℝ≥0∞) (normalEnvelope : I → A → ℝ≥0∞)
    (baseWeight : I → T → ℝ≥0∞)
    (henvelope : ∀ i ∈ head, ∀ p ∈ normalWindow i ×ˢ baseSet i,
      weight p ≤ normalEnvelope i p.1 * baseWeight i p.2)
    (hnormal_measurable : ∀ i ∈ head, Measurable (normalEnvelope i))
    (hbase_measurable : ∀ i ∈ head, Measurable (baseWeight i)) :
    ∫⁻ p in ⋃ i ∈ head, piece i, weight p ∂(mu.prod nu) ≤
      ∑ i ∈ head, (∫⁻ a in normalWindow i, normalEnvelope i a ∂mu) *
        (∫⁻ t in baseSet i, baseWeight i t ∂nu) := by
  rw [lintegral_biUnion_finset hpiece_disjoint hpiece_measurable weight]
  apply Finset.sum_le_sum
  intro i hi
  exact VPSP.P2ProductSectionDomination.lintegral_sectionControlled_le_productEnvelope
    (piece i) (normalWindow i) (baseSet i) (hnormalWindow i hi) (hbaseSet i hi)
    (section_sub i hi) weight (normalEnvelope i) (baseWeight i)
    (henvelope i hi) (hnormal_measurable i hi) (hbase_measurable i hi)

/-- Data needed to turn local physical section estimates into one global tube
estimate.  `owner` is the declared refined physical-base incidence: each
refined physical piece is charged once, to the base index `owner i`.

`refined_covers` is intentionally an equality of physical sets.  A
zero-fibre cover, an a.e. equality for an unrelated measure, or a cover by
coordinate sources cannot be substituted for it. -/
structure PhysicalTubeReassemblyCertificate
    {X : Type*} [MeasurableSpace X] (mu : Measure X) where
  physicalTube : ℕ → Set X
  refinedPiece : ℕ → Set X
  owner : ℕ → ℕ
  baseCharge : ℕ → ℝ
  multiplicity : ℕ → ℝ
  refined_measurable : ∀ i, MeasurableSet (refinedPiece i)
  refined_pairwise_disjoint : Pairwise (Function.onFun Disjoint refinedPiece)
  refined_subset_tube : ∀ i, refinedPiece i ⊆ physicalTube i
  refined_covers : (⋃ i, refinedPiece i) = ⋃ i, physicalTube i
  baseCharge_nonneg : ∀ j, 0 ≤ baseCharge j
  multiplicity_nonneg : ∀ i, 0 ≤ multiplicity i
  weightedCharge_summable : Summable (fun i => multiplicity i * baseCharge (owner i))

namespace PhysicalTubeReassemblyCertificate

variable {X : Type*} [MeasurableSpace X] {mu : Measure X}

/-- The actual finite-noise mass carried by one assigned physical piece. -/
def refinedMass (certificate : PhysicalTubeReassemblyCertificate mu)
    (density : X → ℝ) (i : ℕ) : ℝ :=
  ∫ x in certificate.refinedPiece i, density x ∂mu

/-- A physical refinement reassembles the literal physical tube union exactly.
The equality is valid for an arbitrary integrable density; positivity is only
needed for the subsequent Gaussian upper bound. -/
theorem integralOn_iUnion_physicalTube_eq_tsum_refinedMass
    (certificate : PhysicalTubeReassemblyCertificate mu) (density : X → ℝ)
    (hdensity : IntegrableOn density (⋃ i, certificate.physicalTube i) mu) :
    ∫ x in (⋃ i, certificate.physicalTube i), density x ∂mu =
      ∑' i, certificate.refinedMass density i := by
  rw [← certificate.refined_covers]
  apply integral_iUnion certificate.refined_measurable
    certificate.refined_pairwise_disjoint
  simpa only [certificate.refined_covers] using hdensity

/-- If every actual refined physical section is bounded by its assigned
Gaussian charge, the literal physical tube union has the corresponding
global bound.  The right side retains the supplied multiplicity explicitly.
-/
theorem integralOn_iUnion_physicalTube_le_gaussianCharges
    (certificate : PhysicalTubeReassemblyCertificate mu)
    (density : X → ℝ) (scale : ℝ)
    (hdensity : IntegrableOn density (⋃ i, certificate.physicalTube i) mu)
    (hdensity_nonneg : ∀ x, 0 ≤ density x)
    (hsection : ∀ i, certificate.refinedMass density i ≤
      scale * (certificate.multiplicity i * certificate.baseCharge (certificate.owner i))) :
    ∫ x in (⋃ i, certificate.physicalTube i), density x ∂mu ≤
      scale * ∑' i, certificate.multiplicity i * certificate.baseCharge (certificate.owner i) := by
  have hmass_nonneg : ∀ i, 0 ≤ certificate.refinedMass density i := by
    intro i
    unfold refinedMass
    exact integral_nonneg fun x => hdensity_nonneg x
  have hcharge_nonneg : ∀ i, 0 ≤
      certificate.multiplicity i * certificate.baseCharge (certificate.owner i) := by
    intro i
    exact mul_nonneg (certificate.multiplicity_nonneg i)
      (certificate.baseCharge_nonneg (certificate.owner i))
  have hscaled_summable : Summable (fun i =>
      scale * (certificate.multiplicity i * certificate.baseCharge (certificate.owner i))) :=
    certificate.weightedCharge_summable.mul_left scale
  have hmass_summable : Summable (certificate.refinedMass density) :=
    hscaled_summable.of_nonneg_of_le hmass_nonneg hsection
  rw [integralOn_iUnion_physicalTube_eq_tsum_refinedMass certificate density hdensity]
  calc
    ∑' i, certificate.refinedMass density i ≤
        ∑' i, scale * (certificate.multiplicity i * certificate.baseCharge (certificate.owner i)) :=
      hmass_summable.tsum_le_tsum hsection hscaled_summable
    _ = scale * ∑' i, certificate.multiplicity i * certificate.baseCharge (certificate.owner i) :=
      tsum_mul_left

end PhysicalTubeReassemblyCertificate

/-- Budget-coherence bridge: a single global budget sequence `budget` is
declared; the explicit hypothesis `hbudget_coherence` requires that, on the
geometry and envelopes supplied to the sufficient-condition theorem, the
product-envelope integral at index `i` is pointwise bounded by `budget i`.
Under that hypothesis the theorem's sum-section-budget conclusion reduces
literally to `≤ ∑ i ∈ head, budget i`, so the caller does not need to carry
the inner envelopes into the global statement. -/
theorem physicalTubeReassemblySufficient_with_budget_coherence
    {A T I : Type*} [MeasurableSpace A] [MeasurableSpace T] [DecidableEq I]
    {mu : Measure A} {nu : Measure T} [SFinite mu] [SFinite nu]
    (head : Finset I) (piece : I → Set (A × T))
    (normalWindow : I → Set A) (baseSet : I → Set T)
    (hpiece_measurable : ∀ i ∈ head, MeasurableSet (piece i))
    (hpiece_disjoint : (head : Set I).PairwiseDisjoint piece)
    (section_sub : ∀ i ∈ head, piece i ⊆ normalWindow i ×ˢ baseSet i)
    (hnormalWindow : ∀ i ∈ head, MeasurableSet (normalWindow i))
    (hbaseSet : ∀ i ∈ head, MeasurableSet (baseSet i))
    (weight : A × T → ℝ≥0∞) (normalEnvelope : I → A → ℝ≥0∞)
    (baseWeight : I → T → ℝ≥0∞)
    (henvelope : ∀ i ∈ head, ∀ p ∈ normalWindow i ×ˢ baseSet i,
      weight p ≤ normalEnvelope i p.1 * baseWeight i p.2)
    (hnormal_measurable : ∀ i ∈ head, Measurable (normalEnvelope i))
    (hbase_measurable : ∀ i ∈ head, Measurable (baseWeight i))
    (budget : I → ℝ≥0∞)
    (hbudget_coherence : ∀ i ∈ head,
      (∫⁻ a in normalWindow i, normalEnvelope i a ∂mu) *
        (∫⁻ t in baseSet i, baseWeight i t ∂nu) ≤ budget i) :
    ∫⁻ p in ⋃ i ∈ head, piece i, weight p ∂(mu.prod nu) ≤
      ∑ i ∈ head, budget i := by
  have hsection :
      ∫⁻ p in ⋃ i ∈ head, piece i, weight p ∂(mu.prod nu) ≤
        ∑ i ∈ head, (∫⁻ a in normalWindow i, normalEnvelope i a ∂mu) *
          (∫⁻ t in baseSet i, baseWeight i t ∂nu) :=
    lintegralOn_finite_physicalPieces_le_sum_sectionBudgets head piece normalWindow
      baseSet hpiece_measurable hpiece_disjoint section_sub hnormalWindow hbaseSet
      weight normalEnvelope baseWeight henvelope hnormal_measurable hbase_measurable
  exact hsection.trans (Finset.sum_le_sum fun i hi => hbudget_coherence i hi)

end

end VPSP.P2G1_2PhysicalTubeReassemblySufficient

#print axioms VPSP.P2G1_2PhysicalTubeReassemblySufficient.PhysicalTubeReassemblyCertificate
#print axioms VPSP.P2G1_2PhysicalTubeReassemblySufficient.lintegralOn_finite_physicalPieces_le_sum_sectionBudgets
#print axioms VPSP.P2G1_2PhysicalTubeReassemblySufficient.PhysicalTubeReassemblyCertificate.integralOn_iUnion_physicalTube_eq_tsum_refinedMass
#print axioms VPSP.P2G1_2PhysicalTubeReassemblySufficient.PhysicalTubeReassemblyCertificate.integralOn_iUnion_physicalTube_le_gaussianCharges
#print axioms VPSP.P2G1_2PhysicalTubeReassemblySufficient.physicalTubeReassemblySufficient_with_budget_coherence
