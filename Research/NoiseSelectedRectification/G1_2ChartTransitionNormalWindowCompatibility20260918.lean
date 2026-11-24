import Research.NoiseSelectedRectification.P2NSRSEuclideanChartTransition

/-!
# Chart-transition compatibility for a named normal window

The Euclidean rank-selected atlas has an ambient-overlap transition, but the
transition theorem alone does not preserve the zero-normal slice.  This file
isolates the exact extra certificate needed by G1-2: a named window in the
first chart must map into the named window in the second chart.  Once that
certificate is supplied, the physical inverse images agree on the overlap.

No normal-window preservation is inferred from chart overlap.
-/

namespace VPSP.G1_2ChartTransitionNormalWindowCompatibility20260918

open Set
open VPSP.P2NSRSEuclideanChartTransition

noncomputable section

variable {E X Y : Type*}

variable [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

theorem inverse_image_subset_of_transition_window_map
    (cx : OpenPartialHomeomorph E X) (cy : OpenPartialHomeomorph E Y)
    (Wx : Set X) (Wy : Set Y)
    (hmap : ∀ q ∈ Wx, q ∈ (cx.symm.trans cy).source →
      (cx.symm.trans cy) q ∈ Wy) :
    cx.symm '' (Wx ∩ (cx.symm.trans cy).source) ⊆ cy.symm '' Wy := by
  rintro z ⟨q, ⟨hqW, hqsrc⟩, rfl⟩
  refine ⟨(cx.symm.trans cy) q, hmap q hqW hqsrc, ?_⟩
  rw [OpenPartialHomeomorph.trans_apply]
  have hqcy : cx.symm q ∈ cy.source := by
    rw [OpenPartialHomeomorph.trans_source] at hqsrc
    exact hqsrc.2
  exact cy.left_inv hqcy

theorem inverse_image_eq_of_transition_window_bijection
    (cx : OpenPartialHomeomorph E X) (cy : OpenPartialHomeomorph E Y)
    (Wx : Set X) (Wy : Set Y)
    (hmap : ∀ q ∈ Wx, q ∈ (cx.symm.trans cy).source →
      (cx.symm.trans cy) q ∈ Wy)
    (hback : ∀ p ∈ Wy, p ∈ (cy.symm.trans cx).source →
      (cy.symm.trans cx) p ∈ Wx)
    (hsourceX : Wx ⊆ (cx.symm.trans cy).source)
    (hsourceY : Wy ⊆ (cy.symm.trans cx).source) :
    cx.symm '' Wx = cy.symm '' Wy := by
  apply Set.Subset.antisymm
  · intro z hz
    have hz' : z ∈ cx.symm '' (Wx ∩ (cx.symm.trans cy).source) := by
      rcases hz with ⟨q, hq, rfl⟩
      exact ⟨q, ⟨hq, hsourceX hq⟩, rfl⟩
    exact inverse_image_subset_of_transition_window_map cx cy Wx Wy hmap hz'
  · intro z hz
    rcases hz with ⟨p, hp, rfl⟩
    have hpback : (cy.symm.trans cx) p ∈ Wx := hback p hp (hsourceY hp)
    refine ⟨(cy.symm.trans cx) p, hpback, ?_⟩
    rw [OpenPartialHomeomorph.trans_apply]
    have hpcx : cy.symm p ∈ cx.source := by
      rw [OpenPartialHomeomorph.trans_source] at *
      exact (hsourceY hp).2
    exact cx.left_inv hpcx

end
end VPSP.G1_2ChartTransitionNormalWindowCompatibility20260918

#print axioms VPSP.G1_2ChartTransitionNormalWindowCompatibility20260918.inverse_image_subset_of_transition_window_map
#print axioms VPSP.G1_2ChartTransitionNormalWindowCompatibility20260918.inverse_image_eq_of_transition_window_bijection
