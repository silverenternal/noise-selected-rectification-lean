import Research.NoiseSelectedRectification.R7NonlinearQuarticPhaseSmallNoiseBranches

/-!
# Scoped master theorem for the two-branch quartic small-noise model

This file packages the proved one-dimensional local model into one theorem-level
statement.  A branch has a positive prefactor `a`, a positive quadratic
coefficient `b`, and a nonnegative quartic coefficient `c`; at step `n` its
unnormalized density is

`a * exp (-(b * u^2 + c * (n + 1)⁻² * u^4))`.

The theorem below concerns exactly this fixed two-branch model.  Its limiting
law retains the two quadratic Gaussian masses.  It makes no identification
with a moving-chart, global R7, or total-variation statement.
-/

namespace VPSP.R7NonlinearQuarticPhaseSmallNoiseMaster

open Filter Topology
open VPSP.R7NonlinearQuarticPhaseSmallNoise
open VPSP.R7NonlinearQuarticPhaseSmallNoiseBranches

noncomputable section

/-- Parameters of the two fixed local branches in the quartic small-noise
model.  The sign labels are bookkeeping labels for the two normalized masses. -/
structure TwoBranchQuarticSmallNoiseModel where
  aPlus : ℝ
  aMinus : ℝ
  bPlus : ℝ
  bMinus : ℝ
  cPlus : ℝ
  cMinus : ℝ
  aPlus_pos : 0 < aPlus
  aMinus_pos : 0 < aMinus
  bPlus_pos : 0 < bPlus
  bMinus_pos : 0 < bMinus
  cPlus_nonneg : 0 ≤ cPlus
  cMinus_nonneg : 0 ≤ cMinus

/-- The step-`n` normalized positive-branch probability for a model `M`. -/
def positiveBranchProbability (M : TwoBranchQuarticSmallNoiseModel) (n : ℕ) : ℝ :=
  scaledQuarticPositiveBranchProbability
    M.aPlus M.bPlus M.cPlus M.aMinus M.bMinus M.cMinus n

/-- The exact quadratic-Gaussian-mass law selected in the small-noise limit. -/
def quadraticGaussianMassBranchLaw (M : TwoBranchQuarticSmallNoiseModel) : ℝ :=
  (M.aPlus * ∫ u : ℝ, Real.exp (-M.bPlus * u ^ 2)) /
    ((M.aPlus * ∫ u : ℝ, Real.exp (-M.bPlus * u ^ 2)) +
      (M.aMinus * ∫ u : ℝ, Real.exp (-M.bMinus * u ^ 2)))

/-- **Two-branch quartic small-noise master theorem.**  For fixed branch
parameters, the normalized positive-branch probability tends along
`εₙ = (n+1)⁻¹` to the exact normalized quadratic Gaussian masses. -/
theorem tendsto_positiveBranchProbability_quadraticGaussianMassBranchLaw
    (M : TwoBranchQuarticSmallNoiseModel) :
    Tendsto (positiveBranchProbability M) atTop
      (𝓝 (quadraticGaussianMassBranchLaw M)) := by
  exact tendsto_scaledQuarticPositiveBranchProbability_quadratic
    M.aPlus_pos M.aMinus_pos M.bPlus_pos M.bMinus_pos
    M.cPlus_nonneg M.cMinus_nonneg

end
end VPSP.R7NonlinearQuarticPhaseSmallNoiseMaster

#print axioms VPSP.R7NonlinearQuarticPhaseSmallNoiseMaster.tendsto_positiveBranchProbability_quadraticGaussianMassBranchLaw
