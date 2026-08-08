import Mathlib.Analysis.ODE.ExistUnique
import Research.NoiseSelectedRectification.RadialTwistPosteriorVelocityCompactCylinder

/-!
# Uniqueness of actual posterior characteristics inside a compact cylinder

This is the compatibility interface needed to patch local Picard solutions.
It proves uniqueness only while both solutions remain in the same closed
observation ball and time stays preterminal.  It does not assert that either
solution remains there or that a global solution exists.
-/

namespace VPSP.RadialTwistPosteriorCharacteristicUniqueness

open Set Metric
open scoped NNReal
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorVelocityCompactCylinder

noncomputable section

/-- Two actual posterior ODE solutions with the same initial value agree on a
preterminal interval while both remain in the compact observation ball. -/
theorem eqOn_of_actual_posterior_solutions_mem_closedBall
    {κ c T R : ℝ} {f g : ℝ → ℝ × ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1) (hR : 0 ≤ R)
    (hf : ContinuousOn f (Icc (0 : ℝ) T))
    (hf' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt f (posteriorVelocity κ c t (f t)) (Ici t) t)
    (hfs : ∀ t ∈ Ico (0 : ℝ) T, f t ∈ closedBall 0 R)
    (hg : ContinuousOn g (Icc (0 : ℝ) T))
    (hg' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g (posteriorVelocity κ c t (g t)) (Ici t) t)
    (hgs : ∀ t ∈ Ico (0 : ℝ) T, g t ∈ closedBall 0 R)
    (h0 : f 0 = g 0) :
    EqOn f g (Icc (0 : ℝ) T) := by
  obtain ⟨m, hm, hnorm, hlipschitz⟩ :=
    exists_floor_actual_posteriorVelocity_bounds
      (κ := κ) (c₀ := c) (c₁ := c) hc le_rfl hc1 hT0 hT1 hR
  let K : ℝ≥0 := compactNumeratorLipschitzNNReal c T R / m +
    compactNumeratorNormNNReal c T R *
      compactDenominatorLipschitzNNReal c T R / (m * m)
  apply ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => closedBall (0 : ℝ × ℝ) R) (K := K)
      (f := f) (g := g)
  · intro t ht
    exact hlipschitz c ⟨le_rfl, le_rfl⟩ t ⟨ht.1, ht.2.le⟩
  · exact hf
  · exact hf'
  · exact hfs
  · exact hg
  · exact hg'
  · exact hgs
  · exact h0

end

end VPSP.RadialTwistPosteriorCharacteristicUniqueness

#print axioms VPSP.RadialTwistPosteriorCharacteristicUniqueness.eqOn_of_actual_posterior_solutions_mem_closedBall
