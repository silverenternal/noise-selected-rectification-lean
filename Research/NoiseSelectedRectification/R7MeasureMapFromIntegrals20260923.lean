import Research.NoiseSelectedRectification.R7FullSignSquarePushforward20260923

/-!
# Finite measure transport from Bochner indicator identities

A Bochner change-of-variables identity can establish a `Measure.map` equality
only after it is specialized to indicators *and* both measures have finite
mass.  This module packages that exact upgrade.  It is applicable to bounded
away-from-zero square-coordinate windows, but it cannot turn the current
whole-half-line R7 Bochner formula into a map equality: both reference
measures have infinite total mass and Bochner integrals of non-integrable
indicators collapse to zero.
-/

namespace VPSP.R7MeasureMapFromIntegrals20260923

open MeasureTheory Set
noncomputable section

/-- A finite source and finite target are equal after pushforward when every
measurable target indicator has the certified Bochner transport identity.
The finiteness hypotheses are essential: `∫ 1_s` is `μ.real s`, which loses
information when `μ s = ∞`. -/
theorem map_eq_of_indicator_integral_eq
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) (T : A → B)
    (hT : Measurable T)
    (hμfinite : μ Set.univ ≠ (⊤ : ENNReal)) (hνfinite : ν Set.univ ≠ (⊤ : ENNReal))
    (hindicator : ∀ s : Set B, MeasurableSet s →
      (∫ x, (T ⁻¹' s).indicator (1 : A → ℝ) x ∂μ) =
        ∫ y, s.indicator (1 : B → ℝ) y ∂ν) :
    Measure.map T μ = ν := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hT hs]
  have hreal := hindicator s hs
  rw [integral_indicator_one (hT hs), integral_indicator_one hs] at hreal
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def] at hreal
  rcases (ENNReal.toReal_eq_toReal_iff _ _).mp hreal with heq | hbad | hbad
  · exact heq
  · exact False.elim ((measure_ne_top_of_subset (μ := ν) (s := Set.univ) (t := s) (Set.subset_univ s) hνfinite) hbad.2)
  · exact False.elim ((measure_ne_top_of_subset (μ := μ) (s := Set.univ) (t := T ⁻¹' s) (Set.subset_univ (T ⁻¹' s)) hμfinite) hbad.1)

end
end VPSP.R7MeasureMapFromIntegrals20260923

#print axioms VPSP.R7MeasureMapFromIntegrals20260923.map_eq_of_indicator_integral_eq
