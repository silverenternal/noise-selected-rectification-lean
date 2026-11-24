import Research.NoiseSelectedRectification.N1GenericFiniteNoiseIntegratedCharge20260925

/-!
# Energy-factor obstruction to an unweighted global finite-noise budget

The local integrated finite-noise factor contains
`exp ((‖x‖ + rho)^2 / 2)`.  This file records a scalar kernel-checked
obstruction: even along the integer ray `x = 2 n`, that energy factor has no
finite uniform `ENNReal` bound.  Thus pointwise finiteness, or finiteness of
an unrelated Gaussian-weighted `G_q` integral, cannot by itself discharge the
uniform-factor premise used by the same-allocation reassembly.
-/

namespace VPSP.N1IntegratedFiniteNoiseEnergyFactorObstruction20260925

open scoped ENNReal

noncomputable section

/-- The literal exponential energy factor appearing in
`integratedFiniteNoiseFactor`, restricted to the scalar integer ray and with
`rho = 0`. -/
def integerRayEnergyFactor (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((((2 * n : ℕ) : ℝ) ^ 2) / 2))

/-- Every natural number is bounded by the corresponding integer-ray energy
factor.  This makes the failure of a finite global supremum explicit. -/
theorem natCast_le_integerRayEnergyFactor (n : ℕ) :
    (n : ℝ≥0∞) ≤ integerRayEnergyFactor n := by
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  calc
    (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    _ ≤ Real.exp (n : ℝ) := Real.add_one_le_exp _
    _ ≤ Real.exp ((((2 * n : ℕ) : ℝ) ^ 2) / 2) := by
      apply Real.exp_le_exp.mpr
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hn1 : (1 : ℝ) ≤ n := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)
        norm_num
        nlinarith [sq_nonneg (n : ℝ)]

/-- There is no finite uniform constant for the exponential term already
present in the explicit centre factor. -/
theorem no_finite_uniform_integerRayEnergyFactor :
    ¬ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ, integerRayEnergyFactor n ≤ C := by
  rintro ⟨C, hC, hall⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C.toReal
  have hlt : C < (n : ℝ≥0∞) := by
    apply (ENNReal.toReal_lt_toReal hC (ENNReal.natCast_ne_top n)).mp
    simpa using hn
  exact (not_lt_of_ge ((natCast_le_integerRayEnergyFactor n).trans (hall n))) hlt

end

end VPSP.N1IntegratedFiniteNoiseEnergyFactorObstruction20260925

#print axioms VPSP.N1IntegratedFiniteNoiseEnergyFactorObstruction20260925.natCast_le_integerRayEnergyFactor
#print axioms VPSP.N1IntegratedFiniteNoiseEnergyFactorObstruction20260925.no_finite_uniform_integerRayEnergyFactor
