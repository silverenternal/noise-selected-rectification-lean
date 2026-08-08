import Research.NoiseSelectedRectification.P1UniformlySeparatedCleanFibreClass

/-!
# Local posterior rescaling for nonperiodic uniformly-separated profiles

The statement has no periodicity hypothesis.  These are the exact local
identities used in the analytic dominated-convergence part of the posterior
theorem; they retain the finite-noise nonlinear term instead of replacing it
by its limit before the estimate.
-/

namespace VPSP.P2UniformlySeparatedSheetRescaling

open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile

noncomputable section

/-- Physical normal rescaling about the actual rank-one sheet. -/
def sheetRescaling (epsilon : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, epsilon * p.2)

/-- Exact likelihood energy after the literal normal rescaling. -/
theorem energy_sheetRescaling (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon s u : ℝ) :
    profile.energy (sheetRescaling epsilon (s, u)) =
      epsilon ^ 2 * u ^ 2 *
        (profile.g s ^ 2 + (epsilon * u - 1) ^ 2) := by
  rw [profile.energy_on_sheet]
  simp only [sheetRescaling]
  ring

/-- On the physical sheet tube the exact finite-noise exponent has a
profile-independent Gaussian lower bound in the rescaled normal coordinate.
This is the domination estimate used for the actual, unnormalised posterior
numerator before any normalization. -/
theorem rescaled_sheet_exponent_lower_bound
    (profile : UniformlySeparatedSimpleRootProfile) {epsilon s u : ℝ}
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

end VPSP.P2UniformlySeparatedSheetRescaling

#print axioms VPSP.P2UniformlySeparatedSheetRescaling.energy_sheetRescaling
#print axioms VPSP.P2UniformlySeparatedSheetRescaling.rescaled_sheet_exponent_lower_bound
