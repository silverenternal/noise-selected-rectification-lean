import Research.NoiseSelectedRectification.R7NonlinearQuarticPhaseSmallNoise

/-!
# Two-branch normalized small-noise law for the rescaled quartic phase

For two fixed local branches with positive prefactors, each carrying its own
nonnegative quartic correction, the exact normalized positive-branch mass
converges under the reciprocal small-noise schedule.  Its limit retains the
quadratic Gaussian masses, so this statement does not identify the result
with a bare inverse-determinant law.
-/

namespace VPSP.R7NonlinearQuarticPhaseSmallNoiseBranches

open MeasureTheory Filter Topology
open VPSP.R7NonlinearQuarticPhaseSmallNoise

noncomputable section

/-- Exact unnormalised mass of one rescaled local quartic branch. -/
def scaledQuarticBranchMass (a b c : ℝ) (n : ℕ) : ℝ :=
  a * ∫ u : ℝ, scaledQuarticPhaseDensity b c n u

/-- The exact normalized probability of the positive branch in the two-branch
rescaled local model. -/
def scaledQuarticPositiveBranchProbability
    (aPlus bPlus cPlus aMinus bMinus cMinus : ℝ) (n : ℕ) : ℝ :=
  scaledQuarticBranchMass aPlus bPlus cPlus n /
    (scaledQuarticBranchMass aPlus bPlus cPlus n +
      scaledQuarticBranchMass aMinus bMinus cMinus n)

/-- The limiting quadratic normal mass is strictly positive. -/
theorem quadraticGaussianMass_pos {b : ℝ} (hb : 0 < b) :
    0 < ∫ u : ℝ, Real.exp (-b * u ^ 2) := by
  have hint : Integrable (fun u : ℝ => Real.exp (-b * u ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hnonneg : 0 ≤ (fun u : ℝ => Real.exp (-b * u ^ 2)) := by
    intro u
    exact (Real.exp_pos _).le
  have hsupp : Function.support (fun u : ℝ => Real.exp (-b * u ^ 2)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    rw [Function.mem_support]
    exact (Real.exp_pos _).ne'
  apply (integral_pos_iff_support_of_nonneg hnonneg hint).2
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Each fixed branch mass has its explicit quadratic small-noise limit. -/
theorem tendsto_scaledQuarticBranchMass_quadratic
    {a b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (scaledQuarticBranchMass a b c) atTop
      (𝓝 (a * ∫ u : ℝ, Real.exp (-b * u ^ 2))) := by
  unfold scaledQuarticBranchMass
  simpa using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).mul
      (tendsto_integral_scaledQuarticPhaseDensity_quadratic hb hc))

/-- Exact two-branch consequence: the normalized positive sign probability
converges to the normalized quadratic-mass law. -/
theorem tendsto_scaledQuarticPositiveBranchProbability_quadratic
    {aPlus aMinus bPlus bMinus cPlus cMinus : ℝ}
    (haPlus : 0 < aPlus) (haMinus : 0 < aMinus)
    (hbPlus : 0 < bPlus) (hbMinus : 0 < bMinus)
    (hcPlus : 0 ≤ cPlus) (hcMinus : 0 ≤ cMinus) :
    Tendsto
      (scaledQuarticPositiveBranchProbability
        aPlus bPlus cPlus aMinus bMinus cMinus)
      atTop
      (𝓝 (((aPlus * (∫ u : ℝ, Real.exp (-bPlus * u ^ 2))) /
        ((aPlus * (∫ u : ℝ, Real.exp (-bPlus * u ^ 2))) +
          (aMinus * (∫ u : ℝ, Real.exp (-bMinus * u ^ 2))))))) := by
  have hplus := tendsto_scaledQuarticBranchMass_quadratic
    (a := aPlus) hbPlus hcPlus
  have hminus := tendsto_scaledQuarticBranchMass_quadratic
    (a := aMinus) hbMinus hcMinus
  have hden : Tendsto
      (fun n : ℕ => scaledQuarticBranchMass aPlus bPlus cPlus n +
        scaledQuarticBranchMass aMinus bMinus cMinus n)
      atTop
      (𝓝 ((aPlus * (∫ u : ℝ, Real.exp (-bPlus * u ^ 2))) +
        (aMinus * (∫ u : ℝ, Real.exp (-bMinus * u ^ 2))))) := by
    exact hplus.add hminus
  have hden_ne : (aPlus * (∫ u : ℝ, Real.exp (-bPlus * u ^ 2))) +
      (aMinus * (∫ u : ℝ, Real.exp (-bMinus * u ^ 2))) ≠ 0 := by
    have hp : 0 < aPlus * ∫ u : ℝ, Real.exp (-bPlus * u ^ 2) :=
      mul_pos haPlus (quadraticGaussianMass_pos hbPlus)
    have hm : 0 < aMinus * ∫ u : ℝ, Real.exp (-bMinus * u ^ 2) :=
      mul_pos haMinus (quadraticGaussianMass_pos hbMinus)
    exact ne_of_gt (add_pos hp hm)
  unfold scaledQuarticPositiveBranchProbability
  exact hplus.div hden hden_ne

end
end VPSP.R7NonlinearQuarticPhaseSmallNoiseBranches

#print axioms VPSP.R7NonlinearQuarticPhaseSmallNoiseBranches.quadraticGaussianMass_pos
#print axioms VPSP.R7NonlinearQuarticPhaseSmallNoiseBranches.tendsto_scaledQuarticPositiveBranchProbability_quadratic
