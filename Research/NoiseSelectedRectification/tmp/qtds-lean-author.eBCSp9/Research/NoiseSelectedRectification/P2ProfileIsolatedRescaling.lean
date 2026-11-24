import Research.NoiseSelectedRectification.P2ProfileLiteralComplementGap

/-!
# Literal isolated-branch normal rescaling for the profile calibration

This module supplies the genuine rank-two counterpart to the selected-sheet
rescaling.  It derives the finite-noise quadratic likelihood coercivity from
the profile's F-side local root coercivity at the same physical radius used by
the literal allocation and complement gap.  It proves no posterior limit and
introduces no per-root likelihood budget.
-/

namespace VPSP.P2ProfileIsolatedRescaling

open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile

noncomputable section

/-- Literal two-normal rescaling at the actual isolated root `(r,1)`. -/
def isolatedRescaling (r epsilon u v : ℝ) : ℝ × ℝ :=
  isolatedTubeCoordinate r (epsilon * u) (epsilon * v)

/-- Exact finite-noise isolated energy identity.  The nonlinear `(1+εv)^2`
factor is retained rather than replaced by its limiting value. -/
theorem energy_isolatedRescaling
    (profile : UniformlySeparatedSimpleRootProfile) (r epsilon u v : ℝ) :
    profile.energy (isolatedRescaling r epsilon u v) =
      (1 + epsilon * v) ^ 2 *
        (profile.g (r + epsilon * u) ^ 2 + (epsilon * v) ^ 2) := by
  simpa [isolatedRescaling] using profile.energy_at_isolated r (epsilon * u) (epsilon * v)

/-- At the profile's *same* literal geometry radius, every physical isolated
root tube has a rescaled Gaussian coercivity.  This is uniform in the root;
the remaining countable step is supplied by the separately derived Gaussian
root packing budget. -/
theorem exists_rescaled_isolated_exponent_lower_bound
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ c rho : ℝ, 0 < c ∧ 0 < rho ∧ rho ≤ 1 / 4 ∧
      ∀ ⦃r : ℝ⦄, r ∈ profile.roots → ∀ {epsilon u v : ℝ},
        0 < epsilon → |epsilon * u| ≤ rho → |epsilon * v| ≤ rho →
          (1 - rho) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) / 2 ≤
            profile.energy (isolatedRescaling r epsilon u v) / (2 * epsilon ^ 2) := by
  rcases profile.exists_uniform_physical_geometry with
    ⟨_separation, c, rho, _eta, _hsep, hc, hrho, _hrho_sep, hrho_quarter,
      _heta, _hseparated, hcoercive, _hgap⟩
  refine ⟨c, rho, hc, hrho, hrho_quarter, ?_⟩
  intro r hr epsilon u v hepsilon hu hv
  apply (le_div_iff₀ (by positivity : 0 < 2 * epsilon ^ 2)).2
  have hrho_half : rho ≤ 1 / 2 := by linarith
  have hlocal := profile.isolated_energy_lower_of_local_coercivity
    (r := r) (c := c) (delta := rho) (u := epsilon * u) (v := epsilon * v)
    hc.le hrho_half hv (hcoercive hr hu)
  have hscaled :
      epsilon ^ 2 * ((1 - rho) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2)) ≤
        profile.energy (isolatedRescaling r epsilon u v) := by
    simpa [isolatedRescaling, mul_add, mul_assoc, mul_left_comm, mul_pow] using hlocal
  calc
    ((1 - rho) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) / 2) * (2 * epsilon ^ 2) =
        epsilon ^ 2 * ((1 - rho) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2)) := by ring
    _ ≤ profile.energy (isolatedRescaling r epsilon u v) := hscaled

end

end VPSP.P2ProfileIsolatedRescaling

#print axioms VPSP.P2ProfileIsolatedRescaling.energy_isolatedRescaling
#print axioms VPSP.P2ProfileIsolatedRescaling.exists_rescaled_isolated_exponent_lower_bound
