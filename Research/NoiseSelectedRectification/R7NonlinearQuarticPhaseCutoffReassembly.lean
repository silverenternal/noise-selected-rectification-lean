import Research.NoiseSelectedRectification.R7NonlinearQuarticPhaseCutoff

/-!
# Literal hard-cutoff reassembly for the nonlinear quartic R7 phase

This module connects the actual retained interval integral `|u| ≤ N` to the
full quartic phase mass and its literal omitted tail `N < |u|`.  Consequently,
the normalized probability formed from the two actual retained branch
integrals is definitionally the already-established full-minus-tail cutoff
ratio.
-/

namespace VPSP.R7NonlinearQuarticPhaseCutoffReassembly

open MeasureTheory Filter Topology
open VPSP.R7NonlinearQuarticPhaseCutoff
open VPSP.R7FixedBranchCutoffStability
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

noncomputable section

/-- The literal quartic phase mass retained in the closed symmetric cutoff. -/
def quarticPhaseHardCutoffMass (b c : ℝ) (N : ℕ) : ℝ :=
  ∫ u : ℝ in {u | |u| ≤ (N : ℝ)}, quarticPhaseDensity b c u

/-- The actual unnormalised retained mass of a branch with prefactor `a`. -/
def quarticPhaseHardCutoffBranchMass (a b c : ℝ) (N : ℕ) : ℝ :=
  a * quarticPhaseHardCutoffMass b c N

/-- The actual normalized positive-branch probability after applying the same
literal symmetric cutoff to both quartic branches. -/
def quarticPhaseHardCutoffPositiveBranchProbability
    (aPlus bPlus cPlus aMinus bMinus cMinus : ℝ) (N : ℕ) : ℝ :=
  quarticPhaseHardCutoffBranchMass aPlus bPlus cPlus N /
    (quarticPhaseHardCutoffBranchMass aPlus bPlus cPlus N +
      quarticPhaseHardCutoffBranchMass aMinus bMinus cMinus N)

/-- The retained closed cutoff and the open outside tail partition the full
quartic phase mass exactly. -/
theorem quarticPhaseHardCutoffMass_add_tail_eq_integral
    {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (N : ℕ) :
    quarticPhaseHardCutoffMass b c N + quarticPhaseTail b c N =
      ∫ u : ℝ, quarticPhaseDensity b c u := by
  let B : Set ℝ := {u | |u| ≤ (N : ℝ)}
  have hB : MeasurableSet B :=
    measurableSet_le measurable_id.abs (measurable_const : Measurable (fun _ : ℝ => (N : ℝ)))
  have hcomp : Bᶜ = {u : ℝ | (N : ℝ) < |u|} := by
    ext u
    simp [B, not_le]
  unfold quarticPhaseHardCutoffMass quarticPhaseTail
  rw [← hcomp]
  exact integral_add_compl hB (integrable_quarticPhaseDensity hb hc)

/-- Equivalently, the literal retained cutoff mass is full mass plus the
signed full-minus-tail remainder used by cutoff stability. -/
theorem quarticPhaseHardCutoffMass_eq_integral_add_remainder
    {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (N : ℕ) :
    quarticPhaseHardCutoffMass b c N =
      (∫ u : ℝ, quarticPhaseDensity b c u) + quarticPhaseRemainder b c N := by
  rw [quarticPhaseRemainder]
  linarith [quarticPhaseHardCutoffMass_add_tail_eq_integral hb hc N]

/-- Each actual retained branch mass is exactly its full mass plus the
prefactor-scaled literal remainder. -/
theorem quarticPhaseHardCutoffBranchMass_eq_full_add_remainder
    {a b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (N : ℕ) :
    quarticPhaseHardCutoffBranchMass a b c N =
      a * (∫ u : ℝ, quarticPhaseDensity b c u) +
        a * quarticPhaseRemainder b c N := by
  unfold quarticPhaseHardCutoffBranchMass
  rw [quarticPhaseHardCutoffMass_eq_integral_add_remainder hb hc N]
  ring

/-- The probability built from the actual retained cutoff integrals is exactly
`cutoffPositiveSignMass` with the full nonlinear masses and literal tails. -/
theorem quarticPhaseHardCutoffPositiveBranchProbability_eq_cutoffPositiveSignMass
    {aPlus aMinus bPlus bMinus cPlus cMinus : ℝ}
    (hbPlus : 0 < bPlus) (hbMinus : 0 < bMinus)
    (hcPlus : 0 ≤ cPlus) (hcMinus : 0 ≤ cMinus) (N : ℕ) :
    quarticPhaseHardCutoffPositiveBranchProbability
        aPlus bPlus cPlus aMinus bMinus cMinus N =
      cutoffPositiveSignMass
        (aPlus * ∫ u : ℝ, quarticPhaseDensity bPlus cPlus u)
        (aMinus * ∫ u : ℝ, quarticPhaseDensity bMinus cMinus u)
        (aPlus * quarticPhaseRemainder bPlus cPlus N)
        (aMinus * quarticPhaseRemainder bMinus cMinus N) := by
  unfold quarticPhaseHardCutoffPositiveBranchProbability cutoffPositiveSignMass
  rw [quarticPhaseHardCutoffBranchMass_eq_full_add_remainder hbPlus hcPlus N,
    quarticPhaseHardCutoffBranchMass_eq_full_add_remainder hbMinus hcMinus N]
  ring


/-- The literal two-branch cutoff probability converges to the normalized full
nonlinear phase law.  This is the existing full-minus-tail convergence theorem
transported through the exact retained-integral identity above. -/
theorem tendsto_quarticPhaseHardCutoffPositiveBranchProbability
    {aPlus aMinus bPlus bMinus cPlus cMinus : ℝ}
    (haPlus : 0 < aPlus) (haMinus : 0 < aMinus)
    (hbPlus : 0 < bPlus) (hbMinus : 0 < bMinus)
    (hcPlus : 0 ≤ cPlus) (hcMinus : 0 ≤ cMinus) :
    Tendsto
      (quarticPhaseHardCutoffPositiveBranchProbability
        aPlus bPlus cPlus aMinus bMinus cMinus)
      atTop
      (𝓝 (positiveSignMass
        (aPlus * ∫ u : ℝ, quarticPhaseDensity bPlus cPlus u)
        (aMinus * ∫ u : ℝ, quarticPhaseDensity bMinus cMinus u))) := by
  have heq : quarticPhaseHardCutoffPositiveBranchProbability
      aPlus bPlus cPlus aMinus bMinus cMinus =
      (fun N : ℕ => cutoffPositiveSignMass
        (aPlus * ∫ u : ℝ, quarticPhaseDensity bPlus cPlus u)
        (aMinus * ∫ u : ℝ, quarticPhaseDensity bMinus cMinus u)
        (aPlus * quarticPhaseRemainder bPlus cPlus N)
        (aMinus * quarticPhaseRemainder bMinus cMinus N)) := by
    funext N
    exact quarticPhaseHardCutoffPositiveBranchProbability_eq_cutoffPositiveSignMass
      hbPlus hbMinus hcPlus hcMinus N
  rw [heq]
  exact tendsto_actualQuarticPhasePositiveBranchCutoff
    haPlus haMinus hbPlus hbMinus hcPlus hcMinus

end
end VPSP.R7NonlinearQuarticPhaseCutoffReassembly

#print axioms VPSP.R7NonlinearQuarticPhaseCutoffReassembly.quarticPhaseHardCutoffMass_add_tail_eq_integral
#print axioms VPSP.R7NonlinearQuarticPhaseCutoffReassembly.quarticPhaseHardCutoffPositiveBranchProbability_eq_cutoffPositiveSignMass
