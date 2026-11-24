import Research.NoiseSelectedRectification.N3CemeteryObservableSqueeze20260926

/-!
# N3 finite-head cemetery-tail adapter

This order-theoretic adapter turns the finite-head omitted-observable interface
into the cemetery-tail interface consumed by assembly.  It assumes only an
eventual pointwise domination; no physical allocation or image transport is
introduced.
-/
namespace VPSP.N3FiniteHeadCemeteryTailAdapter20260926

open Filter Topology

/-- A finite-head omitted-observable tail bound transfers to the cemetery term
    under eventual nonnegative domination. -/
theorem exists_finset_eventually_cemetery_lt_of_observable_tail
    (cemetery omitted : Finset ℕ → ℝ → ℝ)
    (hdom : ∀ H : Finset ℕ, ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ cemetery H e ∧ cemetery H e ≤ omitted H e)
    (htail : ∀ {δ : ℝ}, 0 < δ → ∃ H : Finset ℕ,
      ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), omitted H e < δ) :
    ∀ {δ : ℝ}, 0 < δ → ∃ H : Finset ℕ,
      ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), cemetery H e < δ := by
  intro δ hδ
  obtain ⟨H, hH⟩ := htail hδ
  refine ⟨H, ?_⟩
  filter_upwards [hdom H, hH] with e hbound hsmall
  exact lt_of_le_of_lt hbound.2 hsmall

end VPSP.N3FiniteHeadCemeteryTailAdapter20260926

#print axioms VPSP.N3FiniteHeadCemeteryTailAdapter20260926.exists_finset_eventually_cemetery_lt_of_observable_tail
