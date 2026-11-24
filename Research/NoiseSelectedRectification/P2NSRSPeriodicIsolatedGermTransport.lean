import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedConjugacy
import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedRankSelectedAlgebra

/-!
# Explicit periodic source/output transport atoms

The isolated periodic germs are related by an ambient source translation and
an output reflection.  These statements deliberately stop before identifying
the rank-selected local inverses: their coordinate types contain derivative
range and kernel subtypes selected separately at each root.
-/

namespace VPSP.P2NSRSPeriodicIsolatedGermTransport

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPeriodicIsolatedConjugacy

noncomputable section

/-- Ambient source translation taking the root-zero isolated germ to root
`n`. -/
def periodicIsolatedSourceTranslation (n : ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((n : ℝ) + z.1, z.2)

/-- The source translation is invertible, with translation by `-n` as its
inverse. -/
theorem periodicIsolatedSourceTranslation_left_inverse (n : ℤ) :
    Function.LeftInverse (periodicIsolatedSourceTranslation (-n))
      (periodicIsolatedSourceTranslation n) := by
  intro z
  apply Prod.ext <;> simp [periodicIsolatedSourceTranslation]

/-- The source translation carries the root-zero translation chart exactly to
the chart at root `n`. -/
theorem periodicIsolatedSourceTranslation_tubeCoordinate_zero (n : ℤ) (z : ℝ × ℝ) :
    periodicIsolatedSourceTranslation n (periodicIsolatedTubeCoordinate 0 z) =
      periodicIsolatedTubeCoordinate n z := by
  apply Prod.ext <;> simp [periodicIsolatedSourceTranslation,
    periodicIsolatedTubeCoordinate]

/-- The source translation carries the root-zero isolated point to the
`n`-th isolated point. -/
theorem periodicIsolatedSourceTranslation_root_zero (n : ℤ) :
    periodicIsolatedSourceTranslation n (periodicIsolatedPoint 0) =
      periodicIsolatedPoint n := by
  apply Prod.ext <;> simp [periodicIsolatedSourceTranslation, periodicIsolatedPoint]

/-- The explicit source translation and output reflection give a global
conjugacy on the root-zero isolated translation coordinates. -/
theorem periodicMixedForward_sourceOutput_conjugacy (n : ℤ) (z : ℝ × ℝ) :
    periodicMixedForward
        (periodicIsolatedSourceTranslation n (periodicIsolatedTubeCoordinate 0 z)) =
      periodicIsolatedOutputSign n
        (periodicMixedForward (periodicIsolatedTubeCoordinate 0 z)) := by
  rw [periodicIsolatedSourceTranslation_tubeCoordinate_zero]
  exact periodicMixedForward_isolated_conjugacy n z.1 z.2

/-- The output reflection preserves the squared Euclidean residual energy. -/
theorem periodicIsolatedOutputSign_sq_norm (n : ℤ) (z : ℝ × ℝ) :
    (periodicIsolatedOutputSign n z).1 ^ 2 +
        (periodicIsolatedOutputSign n z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  simp only [periodicIsolatedOutputSign]
  have hsign_sq : (((-1 : ℝ) ^ n) ^ 2) = 1 := by
    rw [pow_two, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have heven : n + n = 2 * n := by ring
    rw [heven, zpow_mul]
    norm_num
  rw [mul_pow, hsign_sq, one_mul]

/-- Consequently the physical residual energy is identical at every isolated
root after the explicit source translation. -/
theorem periodicMixedEnergy_sourceTranslation (n : ℤ) (z : ℝ × ℝ) :
    periodicMixedEnergy
        (periodicIsolatedSourceTranslation n (periodicIsolatedTubeCoordinate 0 z)) =
      periodicMixedEnergy (periodicIsolatedTubeCoordinate 0 z) := by
  unfold periodicMixedEnergy
  rw [periodicMixedForward_sourceOutput_conjugacy]
  exact periodicIsolatedOutputSign_sq_norm n
    (periodicMixedForward (periodicIsolatedTubeCoordinate 0 z))

end
end VPSP.P2NSRSPeriodicIsolatedGermTransport

#print axioms VPSP.P2NSRSPeriodicIsolatedGermTransport.periodicIsolatedSourceTranslation_left_inverse
#print axioms VPSP.P2NSRSPeriodicIsolatedGermTransport.periodicMixedForward_sourceOutput_conjugacy
#print axioms VPSP.P2NSRSPeriodicIsolatedGermTransport.periodicMixedEnergy_sourceTranslation
