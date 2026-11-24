import Research.NoiseSelectedRectification.R7FixedMatrixSoftBranchRatioConvergence20260919

/-!
# Fixed-matrix hard/soft branch-law composition (R7)

This atom combines multiplicative soft-factor errors and additive hard-cutoff
remainders.  If both vanish in the stated senses, the normalized branch ratio
converges to the fixed inverse-determinant law.  It is purely finite-matrix
conditional algebra and does not identify actual nonlinear NSR-S errors.
-/

namespace VPSP.R7FixedMatrixHardSoftBranchComposition20260919

open Filter Topology
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms
open VPSP.R7AffineBranchFixedMatrixPhaseBridge

noncomputable section

/-- Branch ratio with both multiplicative soft factors and additive hard-cutoff
remainders. -/
def hardSoftBranchRatio (wPlus wMinus : ℝ)
    (uPlus uMinus rPlus rMinus : ℕ → ℝ) (n : ℕ) : ℝ :=
  (wPlus * uPlus n + rPlus n) /
    (wPlus * uPlus n + rPlus n + (wMinus * uMinus n + rMinus n))

/-- Vanishing multiplicative and additive branch errors preserve the exact
positive branch law. -/
theorem tendsto_hardSoftBranchRatio_of_errors_zero
    {wPlus wMinus : ℝ} (hwPlus : 0 < wPlus) (hwMinus : 0 < wMinus)
    (uPlus uMinus rPlus rMinus : ℕ → ℝ)
    (huPlus : Tendsto uPlus atTop (𝓝 1))
    (huMinus : Tendsto uMinus atTop (𝓝 1))
    (hrPlus : Tendsto rPlus atTop (𝓝 0))
    (hrMinus : Tendsto rMinus atTop (𝓝 0)) :
    Tendsto (hardSoftBranchRatio wPlus wMinus uPlus uMinus rPlus rMinus)
      atTop (𝓝 (positiveSignMass wPlus wMinus)) := by
  have hp : Tendsto (fun n => wPlus * uPlus n + rPlus n)
      atTop (𝓝 wPlus) := by
    simpa using (huPlus.const_mul wPlus).add hrPlus
  have hm : Tendsto (fun n => wMinus * uMinus n + rMinus n)
      atTop (𝓝 wMinus) := by
    simpa using (huMinus.const_mul wMinus).add hrMinus
  have hden : Tendsto
      (fun n => wPlus * uPlus n + rPlus n + (wMinus * uMinus n + rMinus n))
      atTop (𝓝 (wPlus + wMinus)) := hp.add hm
  have hden0 : wPlus + wMinus ≠ 0 := ne_of_gt (add_pos hwPlus hwMinus)
  have hratio := hp.div hden hden0
  change Tendsto
    (fun n => (wPlus * uPlus n + rPlus n) /
      (wPlus * uPlus n + rPlus n + (wMinus * uMinus n + rMinus n)))
    atTop (𝓝 (wPlus / (wPlus + wMinus)))
  exact hratio

/-- Fixed-matrix determinant-weight specialization of the hard/soft composition.
All soft and hard error limits remain explicit hypotheses. -/
theorem tendsto_fixedMatrixHardSoftBranchRatio_of_errors_zero
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ)
    (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (uPlus uMinus rPlus rMinus : ℕ → ℝ)
    (huPlus : Tendsto uPlus atTop (𝓝 1))
    (huMinus : Tendsto uMinus atTop (𝓝 1))
    (hrPlus : Tendsto rPlus atTop (𝓝 0))
    (hrMinus : Tendsto rMinus atTop (𝓝 0)) :
    Tendsto
      (hardSoftBranchRatio (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus) uPlus uMinus rPlus rMinus)
      atTop
      (𝓝 (positiveSignMass (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus))) := by
  exact tendsto_hardSoftBranchRatio_of_errors_zero
    (inverseDeterminantWeight_pos APlus hdetPlus)
    (inverseDeterminantWeight_pos AMinus hdetMinus)
    uPlus uMinus rPlus rMinus huPlus huMinus hrPlus hrMinus

end
end VPSP.R7FixedMatrixHardSoftBranchComposition20260919

#print axioms VPSP.R7FixedMatrixHardSoftBranchComposition20260919.tendsto_hardSoftBranchRatio_of_errors_zero
#print axioms VPSP.R7FixedMatrixHardSoftBranchComposition20260919.tendsto_fixedMatrixHardSoftBranchRatio_of_errors_zero
