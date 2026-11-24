import Research.NoiseSelectedRectification.P2NSRSCanonicalBorelSubcellCOV

/-!
# Inverse-image realization of measurable source subcells

Disjointification need not preserve the shape `Xi '' C` syntactically.  It is
enough to take `C` to be the image of the disjointified physical subcell under
the forward chart.  This file proves that realization abstractly, keeping the
chart-agreement premise explicit.
-/

namespace VPSP.P2NSRSInverseImageSubcell20260925

open Set

noncomputable section

theorem inverse_image_chart_image_eq_subcell
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (chart : OpenPartialHomeomorph X Y) (Xi : Y → X)
    (cell : Set X) (hsub : cell ⊆ chart.source)
    (hagree : ∀ q ∈ chart '' cell, Xi q = chart.symm q) :
    Xi '' (chart '' cell) = cell := by
  ext z
  constructor
  · rintro ⟨q, ⟨z', hz'cell, hz'source⟩, rfl⟩
    rw [← hz'source, hagree (chart z') ⟨z', hz'cell, rfl⟩]
    have hinv : chart.symm (chart z') = z' := chart.left_inv (hsub hz'cell)
    simpa [hinv] using hz'cell
  · intro hz
    refine ⟨chart z, ⟨z, hz, rfl⟩, ?_⟩
    rw [hagree (chart z) ⟨z, hz, rfl⟩]
    exact chart.left_inv (hsub hz)

end
end VPSP.P2NSRSInverseImageSubcell20260925

#print axioms VPSP.P2NSRSInverseImageSubcell20260925.inverse_image_chart_image_eq_subcell
