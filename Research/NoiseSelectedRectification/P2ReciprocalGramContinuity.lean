import Research.NoiseSelectedRectification.P2NSRSNormalGramBase
import Mathlib.Topology.Algebra.Order.Field
namespace VPSP.P2ReciprocalGramContinuity
open Filter Topology Set
noncomputable section

/-- Positivity persists on a neighborhood of a continuous positive Gram field. -/
theorem exists_nhds_positive_of_continuousAt
    {X : Type*} [TopologicalSpace X] {q : X → ℝ} {x : X}
    (hq : ContinuousAt q x) (hqx : 0 < q x) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, 0 < q y := by
  have hpre : q ⁻¹' Set.Ioi (0 : ℝ) ∈ 𝓝 x :=
    hq (Ioi_mem_nhds hqx)
  exact ⟨q ⁻¹' Ioi 0, hpre, fun y hy => hy⟩

/-- On that neighborhood the reciprocal Gram field is continuous and positive. -/
theorem continuousAt_reciprocal_of_continuousAt_positive
    {X : Type*} [TopologicalSpace X] {q : X → ℝ} {x : X}
    (hq : ContinuousAt q x) (hqx : 0 < q x) :
    ContinuousAt (fun y => (q y)⁻¹) x ∧ 0 < (q x)⁻¹ := by
  exact ⟨hq.inv₀ (ne_of_gt hqx), inv_pos.mpr hqx⟩

end
end VPSP.P2ReciprocalGramContinuity
#print axioms VPSP.P2ReciprocalGramContinuity.exists_nhds_positive_of_continuousAt
#print axioms VPSP.P2ReciprocalGramContinuity.continuousAt_reciprocal_of_continuousAt_positive
