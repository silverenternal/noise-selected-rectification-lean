import Research.NoiseSelectedRectification.P1PeriodicCleanFibreClass

/-!
# Sheet rescaling algebra for the periodic profile posterior

This is the reusable local calculation needed by P2.  It concerns the
actual residual energy after the physical normal change of variables
`(s,u) ↦ (s, εu)`, rather than a tagged or proxy branch density.  The
analytic dominated-convergence and evidence-normalisation argument remains a
human proof obligation in P2; these identities expose its exact integrand
and its universal normal-direction lower bound.
-/

namespace VPSP.P2PeriodicCleanFibreRescaling

open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile

noncomputable section

/-- Physical normal rescaling around the selected `y = 0` sheet. -/
def sheetRescaling (epsilon : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, epsilon * p.2)

/-- Exact energy after the sheet's physical normal rescaling.  The nonlinear
`(epsilon * u - 1)^2` factor is retained; it must not be silently replaced
by its limiting value in the posterior proof. -/
theorem energy_sheetRescaling (profile : PeriodicSimpleRootProfile)
    (epsilon s u : ℝ) :
    profile.energy (sheetRescaling epsilon (s, u)) =
      epsilon ^ 2 * u ^ 2 *
        (profile.g s ^ 2 + (epsilon * u - 1) ^ 2) := by
  rw [profile.energy_on_sheet]
  simp only [sheetRescaling]
  ring

/-- On the physical sheet tube, the true likelihood exponent has a universal
Gaussian coercivity in the rescaled normal coordinate.  This is precisely
the domination needed before applying DCT to the profile-dependent
integrand. -/
theorem rescaled_sheet_exponent_lower_bound
    (profile : PeriodicSimpleRootProfile) {epsilon s u : ℝ}
    (hepsilon : 0 < epsilon) (htube : |epsilon * u| ≤ 1 / 2) :
    u ^ 2 / 8 ≤ profile.energy (sheetRescaling epsilon (s, u)) /
      (2 * epsilon ^ 2) := by
  apply (le_div_iff₀ (by positivity : 0 < 2 * epsilon ^ 2)).2
  have henergy := profile.sheet_energy_lower_bound (s := s) (h := epsilon * u) htube
  have henergy' : (epsilon * u) ^ 2 / 4 ≤
      profile.energy (sheetRescaling epsilon (s, u)) := by
    simpa [sheetRescaling] using henergy
  calc
    u ^ 2 / 8 * (2 * epsilon ^ 2) = (epsilon * u) ^ 2 / 4 := by ring
    _ ≤ profile.energy (sheetRescaling epsilon (s, u)) := henergy'

end

end VPSP.P2PeriodicCleanFibreRescaling

#print axioms VPSP.P2PeriodicCleanFibreRescaling.energy_sheetRescaling
#print axioms VPSP.P2PeriodicCleanFibreRescaling.rescaled_sheet_exponent_lower_bound
