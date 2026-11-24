import Research.NoiseSelectedRectification.P2NSRSNormalGramBase
import Mathlib.Analysis.InnerProductSpace.NormDet
namespace VPSP.P2FixedRankGramInterface
open Filter Topology
noncomputable section

/-- Conditional fixed-domain interface for a continuously trivialized normal
Gram field. The supplied hq is the analytic consequence that the fixed-rank
trivialization must establish. -/
theorem reciprocal_gram_continuous_of_fixed_rank_interface
    {X U V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {N : X → (U →L[ℝ] V)} {q : X → ℝ} {x : X}
    (_hN : ContinuousAt N x) (_hcal : ∀ y, q y = (N y).toLinearMap.normDet)
    (hq : ContinuousAt q x) (hpos : 0 < q x) :
    ContinuousAt (fun y => (q y)⁻¹) x ∧ 0 < (q x)⁻¹ := by
  exact ⟨hq.inv₀ (ne_of_gt hpos), inv_pos.mpr hpos⟩

end
end VPSP.P2FixedRankGramInterface
#print axioms VPSP.P2FixedRankGramInterface.reciprocal_gram_continuous_of_fixed_rank_interface
