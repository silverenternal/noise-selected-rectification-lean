import Research.NoiseSelectedRectification.P2NSRSNormalToPhysicalSpecAdapter20260925

/-!
# Caller-facing consequences of the normal-to-physical `Spec` adapter

`TransportCertificate.toSpec` is the typed boundary between a normal-coordinate
proof and the physical `Spec` used by the posterior tail assembly.  This file
keeps that boundary explicit while exposing the three consequences a caller
actually needs: one common finite normalized tail, a restricted physical
cell-bound, and a finite majorant budget.  No normal-coordinate estimate is
silently converted into any of the transport fields.
-/

namespace VPSP.P2NSRSNormalToPhysicalSpecCaller20260926

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSPhysicalMajorant
open VPSP.P2NSRSNormalToPhysicalSpecAdapter

noncomputable section

theorem exists_finset_uniform_normalized_tail_lt_of_transport
    {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι]
    {μ : Measure X} {ν : Measure Y} {S : Set X}
    {g : ℝ → X → ℝ≥0∞} {ownerMass : ι → ℝ≥0∞}
    {profileScale : ℝ → ℝ≥0∞}
    (T : TransportCertificate μ ν S g ownerMass profileScale)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ ε, 0 < ε → ε < T.epsilonMax →
      (∑' i : {i // i ∉ head},
        ∫⁻ x, g ε x / profileScale ε ∂μ.restrict (T.cell i)) < δ := by
  exact exists_finset_uniform_normalized_tail_lt T.toSpec
    (fun ε i => T.cell i) (fun ε hε hsmall i => Subset.rfl) hδ

theorem restricted_cellBound_of_transport
    {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι]
    {μ : Measure X} {ν : Measure Y} {S : Set X}
    {g : ℝ → X → ℝ≥0∞} {ownerMass : ι → ℝ≥0∞}
    {profileScale : ℝ → ℝ≥0∞}
    (T : TransportCertificate μ ν S g ownerMass profileScale)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < T.epsilonMax) (i : ι)
    {E : Set X} (hE : E ⊆ T.cell i) :
    ∫⁻ x, g ε x ∂μ.restrict E ≤ profileScale ε * ownerMass i := by
  exact lintegral_g_restrict_le_profileScale_mul_ownerMass T.toSpec hε hsmall i hE

theorem allocated_majorant_tsum_ne_top_of_transport
    {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι]
    {μ : Measure X} {ν : Measure Y} {S : Set X}
    {g : ℝ → X → ℝ≥0∞} {ownerMass : ι → ℝ≥0∞}
    {profileScale : ℝ → ℝ≥0∞}
    (T : TransportCertificate μ ν S g ownerMass profileScale) :
    (∑' i, ∫⁻ x, T.majorant i x ∂μ.restrict (T.cell i)) ≠ ∞ := by
  exact T.summable

end
end VPSP.P2NSRSNormalToPhysicalSpecCaller20260926

#print axioms VPSP.P2NSRSNormalToPhysicalSpecCaller20260926.exists_finset_uniform_normalized_tail_lt_of_transport
#print axioms VPSP.P2NSRSNormalToPhysicalSpecCaller20260926.restricted_cellBound_of_transport
#print axioms VPSP.P2NSRSNormalToPhysicalSpecCaller20260926.allocated_majorant_tsum_ne_top_of_transport
