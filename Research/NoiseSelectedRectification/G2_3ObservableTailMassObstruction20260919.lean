import Research.NoiseSelectedRectification.P2G2_3ObservableMassTailBridge20260918

/-!
# G2-3 obstruction: tail mass does not create an observable decomposition

The BL reassembly theorem correctly requires an observable-wise discrepancy
bound.  A scalar tail-mass limit by itself contains no relation between the
full law and its finite head.  This file records the exact logical failure in
the same punctured-neighbourhood filter used by the BL statements.
-/

namespace VPSP.G2_3ObservableTailMassObstruction20260919

open Filter MeasureTheory Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

theorem no_observable_bound_from_zero_tail_mass_alone
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law head : ℝ → Measure X) (test : X → ℝ)
    (_htest : IsUnitBoundedLipschitz test)
    (hseparates : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 < |(∫ x, test x ∂law epsilon) - (∫ x, test x ∂head epsilon)|) :
    ¬ (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |(∫ x, test x ∂law epsilon) - (∫ x, test x ∂head epsilon)| ≤ 0) := by
  intro hzero
  have hboth := hseparates.and hzero
  obtain ⟨epsilon, hpos, hle⟩ := hboth.exists
  exact (not_lt_of_ge hle) hpos

end
end VPSP.G2_3ObservableTailMassObstruction20260919

#print axioms VPSP.G2_3ObservableTailMassObstruction20260919.no_observable_bound_from_zero_tail_mass_alone
