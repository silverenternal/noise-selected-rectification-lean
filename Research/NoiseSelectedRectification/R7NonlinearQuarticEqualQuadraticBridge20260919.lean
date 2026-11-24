import Research.NoiseSelectedRectification.R7NonlinearQuarticPhaseSmallNoiseMaster

/-!
# Equal-quadratic nonlinear branch bridge

This file extracts the strongest determinant-style consequence available in the
fixed quartic local model.  When the two branches have the same positive
quadratic coefficient, their Gaussian core masses are identical, so the
small-noise branch law reduces exactly to the prefactor ratio.  The quartic
coefficients may still be different and disappear only in the limit.  The
statement is deliberately scoped to the literal fixed one-dimensional model;
it does not identify a general NSR-S phase or a global posterior.
-/

namespace VPSP.R7NonlinearQuarticEqualQuadraticBridge

open MeasureTheory Filter Topology
open VPSP.R7NonlinearQuarticPhaseSmallNoise
open VPSP.R7NonlinearQuarticPhaseSmallNoiseBranches
open VPSP.R7NonlinearQuarticPhaseSmallNoiseMaster

noncomputable section

/-- If both branches have the same quadratic coefficient, their limiting
quadratic-mass law is the elementary prefactor ratio. -/
theorem quadraticGaussianMassBranchLaw_eq_prefactorRatio
    (M : TwoBranchQuarticSmallNoiseModel)
    (hquad : M.bPlus = M.bMinus) :
    quadraticGaussianMassBranchLaw M =
      M.aPlus / (M.aPlus + M.aMinus) := by
  unfold quadraticGaussianMassBranchLaw
  rw [hquad]
  let I : ℝ := ∫ u : ℝ, Real.exp (-M.bMinus * u ^ 2)
  have hI : 0 < I := by
    dsimp [I]
    exact quadraticGaussianMass_pos M.bMinus_pos
  have hsum : M.aPlus * I + M.aMinus * I =
      (M.aPlus + M.aMinus) * I := by ring
  rw [hsum]
  have hA : 0 < M.aPlus + M.aMinus := add_pos M.aPlus_pos M.aMinus_pos
  have hneA : M.aPlus + M.aMinus ≠ 0 := ne_of_gt hA
  have hneI : I ≠ 0 := ne_of_gt hI
  have hnum : (∫ u : ℝ, Real.exp (-M.bMinus * u ^ 2)) = I := by rfl
  rw [hnum]
  field_simp [hneA, hneI]

/-- Fixed quartic small-noise law with equal quadratic cores.  The quartic
coefficients can differ arbitrarily subject to nonnegativity, yet the limiting
branch probability is the prefactor ratio. -/
theorem tendsto_positiveBranchProbability_prefactorRatio
    (M : TwoBranchQuarticSmallNoiseModel)
    (hquad : M.bPlus = M.bMinus) :
    Tendsto (positiveBranchProbability M) atTop
      (𝓝 (M.aPlus / (M.aPlus + M.aMinus))) := by
  have h := tendsto_positiveBranchProbability_quadraticGaussianMassBranchLaw M
  simpa [quadraticGaussianMassBranchLaw_eq_prefactorRatio M hquad] using h

/-- In the equal-quadratic fixed local model, the limiting law is fair exactly
when the two positive branch prefactors agree. -/
theorem prefactorRatio_eq_half_iff
    (M : TwoBranchQuarticSmallNoiseModel) :
    M.aPlus / (M.aPlus + M.aMinus) = (1 / 2 : ℝ) ↔
      M.aPlus = M.aMinus := by
  have hsum : 0 < M.aPlus + M.aMinus := add_pos M.aPlus_pos M.aMinus_pos
  have hne : M.aPlus + M.aMinus ≠ 0 := ne_of_gt hsum
  constructor
  · intro h
    field_simp [hne] at h
    linarith
  · intro h
    rw [h]
    have ha : M.aMinus ≠ 0 := ne_of_gt M.aMinus_pos
    field_simp [ha]
    norm_num

end
end VPSP.R7NonlinearQuarticEqualQuadraticBridge

#print axioms VPSP.R7NonlinearQuarticEqualQuadraticBridge.quadraticGaussianMassBranchLaw_eq_prefactorRatio
#print axioms VPSP.R7NonlinearQuarticEqualQuadraticBridge.tendsto_positiveBranchProbability_prefactorRatio
#print axioms VPSP.R7NonlinearQuarticEqualQuadraticBridge.prefactorRatio_eq_half_iff
