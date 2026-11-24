import Research.NoiseSelectedRectification.N1GenericNormalGramQuantitativeComparison20260925

/-!
# Lower-scale transfer to the canonical normal space

A coercive restriction on any equal-dimensional transverse subspace transfers
with the same constant to the intrinsic canonical normal restriction.  The
proof uses orthogonal projection into the canonical normal space and the
minimal-norm property of that projection.
-/

namespace VPSP.N1CanonicalNormalLowerTransfer20260925

open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.N1GenericNormalGramQuantitativeComparison20260925

noncomputable section

variable {E G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- A lower operator scale on an equal-dimensional transverse subspace is
also a lower scale on the canonical normal restriction. -/
theorem canonicalNormalRestriction_lower_of_subspace_lower
    (B : E →L[ℝ] G) (N : Submodule ℝ E) (c : ℝ)
    (hc : 0 < c)
    (hdim : Module.finrank ℝ N = Module.finrank ℝ (canonicalNormalSpace B))
    (hlower : ∀ v : N, c * ‖v‖ ≤ ‖B v‖) :
    ∀ v : canonicalNormalSpace B,
      c * ‖v‖ ≤ ‖canonicalNormalRestriction B v‖ := by
  let Q := canonicalNormalProjectionFromSubspace B N
  have hfactor (u : N) :
      canonicalNormalRestriction B (Q u) = B u := by
    change B ((canonicalNormalSpace B).starProjection (u : E)) = B (u : E)
    rw [← sub_eq_zero, ← map_sub]
    apply B.toLinearMap.mem_ker.mp
    have hrem := (canonicalNormalSpace B).sub_starProjection_mem_orthogonal (u : E)
    simpa [canonicalNormalSpace] using hrem
  have hQinj : Function.Injective Q := by
    intro u v huv
    have hBu : B u = B v := by rw [← hfactor u, ← hfactor v, huv]
    have hl := hlower (u - v)
    have hzero : B ((u - v : N) : E) = 0 := by
      change B ((u : E) - (v : E)) = 0
      rw [map_sub, hBu, sub_self]
    rw [hzero, norm_zero] at hl
    have hz : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hQsurj : Function.Surjective Q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Q.toLinearMap) hdim).mp hQinj
  intro v
  obtain ⟨u, rfl⟩ := hQsurj v
  calc
    c * ‖Q u‖ ≤ c * ‖u‖ := by
      gcongr
      exact norm_canonicalNormalProjectionFromSubspace_le B N u
    _ ≤ ‖B u‖ := hlower u
    _ = ‖canonicalNormalRestriction B (Q u)‖ := by rw [hfactor]

end
end VPSP.N1CanonicalNormalLowerTransfer20260925

#print axioms VPSP.N1CanonicalNormalLowerTransfer20260925.canonicalNormalRestriction_lower_of_subspace_lower
