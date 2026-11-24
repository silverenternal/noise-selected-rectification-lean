import Research.NoiseSelectedRectification.R7GeneralMatrixSoftCutoffTailVanishing20260919
import Research.NoiseSelectedRectification.R7FixedMatrixMovingScalePhaseBridge20260919

/-!
# Conditional fixed-matrix soft branch-ratio convergence (R7)

A generic multiplicative soft-cutoff bridge: if branch soft factors converge to
one, the normalized two-branch ratio converges to the exact fixed-matrix
determinant-weight law.  This is an algebraic conditional atom and does not
identify the nonlinear NSR-S soft factors.
-/

namespace VPSP.R7FixedMatrixSoftBranchRatioConvergence20260919

open Filter Topology
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms
open VPSP.R7AffineBranchFixedMatrixPhaseBridge

noncomputable section

/-- Two positive determinant weights multiplied by index-dependent soft
factors before normalization. -/
def softBranchRatio (wPlus wMinus : ℝ)
    (uPlus uMinus : ℕ → ℝ) (n : ℕ) : ℝ :=
  (wPlus * uPlus n) / (wPlus * uPlus n + wMinus * uMinus n)

/-- Soft factors converging to one preserve the exact two-branch ratio. -/
theorem tendsto_softBranchRatio_of_tendsto_one
    {wPlus wMinus : ℝ} (hwPlus : 0 < wPlus) (hwMinus : 0 < wMinus)
    (uPlus uMinus : ℕ → ℝ)
    (huPlus : Tendsto uPlus atTop (𝓝 1))
    (huMinus : Tendsto uMinus atTop (𝓝 1)) :
    Tendsto (softBranchRatio wPlus wMinus uPlus uMinus)
      atTop (𝓝 (positiveSignMass wPlus wMinus)) := by
  have hnum : Tendsto (fun n => wPlus * uPlus n) atTop (𝓝 wPlus) := by
    simpa using (huPlus.const_mul wPlus)
  have hnumMinus : Tendsto (fun n => wMinus * uMinus n) atTop (𝓝 wMinus) := by
    simpa using (huMinus.const_mul wMinus)
  have hden : Tendsto (fun n => wPlus * uPlus n + wMinus * uMinus n)
      atTop (𝓝 (wPlus + wMinus)) := hnum.add hnumMinus
  have hden0 : wPlus + wMinus ≠ 0 := ne_of_gt (add_pos hwPlus hwMinus)
  have hratio := hnum.div hden hden0
  change Tendsto
    (fun n => (wPlus * uPlus n) /
      (wPlus * uPlus n + wMinus * uMinus n))
    atTop (𝓝 (wPlus / (wPlus + wMinus)))
  exact hratio

/-- Fixed-matrix specialization: determinant weights remain the limiting ratio
when the two branch soft factors converge to one. -/
theorem tendsto_fixedMatrixSoftBranchRatio_of_tendsto_one
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ)
    (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (uPlus uMinus : ℕ → ℝ)
    (huPlus : Tendsto uPlus atTop (𝓝 1))
    (huMinus : Tendsto uMinus atTop (𝓝 1)) :
    Tendsto
      (softBranchRatio (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus) uPlus uMinus)
      atTop
      (𝓝 (positiveSignMass (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus))) := by
  exact tendsto_softBranchRatio_of_tendsto_one
    (inverseDeterminantWeight_pos APlus hdetPlus)
    (inverseDeterminantWeight_pos AMinus hdetMinus)
    uPlus uMinus huPlus huMinus

end
end VPSP.R7FixedMatrixSoftBranchRatioConvergence20260919

#print axioms VPSP.R7FixedMatrixSoftBranchRatioConvergence20260919.tendsto_softBranchRatio_of_tendsto_one
#print axioms VPSP.R7FixedMatrixSoftBranchRatioConvergence20260919.tendsto_fixedMatrixSoftBranchRatio_of_tendsto_one
