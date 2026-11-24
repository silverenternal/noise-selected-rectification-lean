import Research.NoiseSelectedRectification.P2FiniteLeastIndexAllocationObstruction

/-!
# Own-trace product-saturation countermodel

The later least-index cell in the finite two-rectangle allocation has no own
zero trace.  Consequently it cannot be placed in any product normal window
over the base obtained from that trace.  This is the literal containment
needed before a same-cell product-section charge can be applied.
-/

namespace VPSP.P2LeastIndexOwnTraceProductSaturationCountermodel

open Set
open VPSP.P2FiniteLeastIndexAllocationObstruction

noncomputable section

/-- Tangent/base coordinates read from the later cell's own zero trace. -/
def ownTraceBase : Set ℝ := Prod.fst '' (D1 ∩ zeroFibre)

theorem ownTraceBase_eq_empty : ownTraceBase = ∅ := by
  simp [ownTraceBase, D1_inter_zeroFibre_eq_empty]

/-- The later cell remains nonempty away from its lost zero trace. -/
theorem D1_nonempty : D1.Nonempty := by
  refine ⟨(0, 3 / 2), ?_⟩
  constructor
  · constructor <;> norm_num [U1]
  · intro hU0
    have hge : (1 : ℝ) ≤ 3 / 2 := by norm_num
    exact (not_lt_of_ge hge) hU0.2.2

/-- No normal window can product-saturate the later cell over its own
allocated zero-trace base.  Thus a same-cell product-section comparison is
not a consequence of least-index Borel disjointification. -/
theorem not_exists_ownTrace_product_saturation :
    ¬ ∃ normalWindow : Set ℝ, D1 ⊆ ownTraceBase ×ˢ normalWindow := by
  rintro ⟨normalWindow, hsub⟩
  rcases D1_nonempty with ⟨z, hz⟩
  have hzbase : z.1 ∈ ownTraceBase := (hsub hz).1
  rw [ownTraceBase_eq_empty] at hzbase
  exact hzbase

end

end VPSP.P2LeastIndexOwnTraceProductSaturationCountermodel

#print axioms VPSP.P2LeastIndexOwnTraceProductSaturationCountermodel.ownTraceBase_eq_empty
#print axioms VPSP.P2LeastIndexOwnTraceProductSaturationCountermodel.not_exists_ownTrace_product_saturation
