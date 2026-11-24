import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail

/-!
An explicit physical off-fibre envelope for the literal nonlinear periodic
mixed-codimension witness on its entire rank-one sheet tube. The true normal
Gaussian rate is weaker than the frozen zero-section rate; this file keeps
that loss visible rather than promoting the closed-grid `G_q` value to an
unproved whole-selected-chart estimate.
-/

namespace VPSP.N2PeriodicOffFibrePhysicalEnvelope20260926

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail

noncomputable section

/-- On the entire literal sheet tube, the actual nonlinear residual energy
has at least one-quarter of the squared physical vertical displacement. -/
theorem periodicSheetTube_energy_ge_quarter_normal_sq
    {z : ℝ × ℝ} (hz : z ∈ periodicSheetTube) :
    z.2 ^ 2 / 4 ≤ periodicMixedEnergy z := by
  have hh : |z.2| ≤ 1 / 2 := abs_le.mpr hz.2
  have h := periodicSheet_energy_lower_bound (s := z.1) hh
  have hsin : 0 ≤ Real.sin (Real.pi * z.1) ^ 2 := sq_nonneg _
  have hpre : z.2 ^ 2 / 4 ≤
      z.2 ^ 2 * (Real.sin (Real.pi * z.1) ^ 2 + 1 / 4) := by
    nlinarith [sq_nonneg z.2]
  exact hpre.trans h

/-- A noise-independent physical-tangent Gaussian times a true finite-noise
normal Gaussian dominates the full prior×likelihood density on the entire
nonlinear sheet tube. The normal exponent `1/8` comes from the proved
off-fibre energy lower bound, rather than the frozen coefficient at `h=0`. -/
theorem periodicPosteriorDensity_sheetTube_le_weightedNormalGaussian
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {z : ℝ × ℝ} (hz : z ∈ periodicSheetTube) :
    periodicPosteriorDensity epsilon z ≤
      Real.exp (-(z.2 ^ 2) / (8 * epsilon ^ 2)) *
        Real.exp (-(z.1 ^ 2) / 2) := by
  have henergy := periodicSheetTube_energy_ge_quarter_normal_sq hz
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hlike : periodicAmbientLikelihood epsilon z ≤
      Real.exp (-(z.2 ^ 2) / (8 * epsilon ^ 2)) := by
    unfold periodicAmbientLikelihood
    apply Real.exp_le_exp.mpr
    have hquot : (z.2 ^ 2 / 4) / (2 * epsilon ^ 2) ≤
        periodicMixedEnergy z / (2 * epsilon ^ 2) :=
      div_le_div_of_nonneg_right henergy hden.le
    calc
      -(periodicMixedEnergy z) / (2 * epsilon ^ 2) ≤
          -((z.2 ^ 2 / 4) / (2 * epsilon ^ 2)) := by
            simpa only [neg_div] using neg_le_neg hquot
      _ = -(z.2 ^ 2) / (8 * epsilon ^ 2) := by ring
  have hprior : periodicGaussianPrior z ≤ Real.exp (-(z.1 ^ 2) / 2) := by
    unfold periodicGaussianPrior
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg z.2]
  unfold periodicPosteriorDensity
  calc
    periodicGaussianPrior z * periodicAmbientLikelihood epsilon z ≤
        Real.exp (-(z.1 ^ 2) / 2) *
          Real.exp (-(z.2 ^ 2) / (8 * epsilon ^ 2)) :=
      mul_le_mul hprior hlike (Real.exp_nonneg _)
        (Real.exp_nonneg _)
    _ = _ := mul_comm _ _

/-- The boundary point of the actual sheet tube has strictly less residual
energy than the zero-section frozen quadratic normal energy at `s = 0`.
Thus an off-fibre estimate using that exact frozen exponent needs a genuine
rate loss; the zero-section `G_q` value cannot supply it by itself. -/
theorem periodicSheetTube_frozenNormalEnergy_strict_gap :
    ((0 : ℝ), (1 / 2 : ℝ)) ∈ periodicSheetTube ∧
      periodicMixedEnergy (0, (1 / 2 : ℝ)) < (1 / 2 : ℝ) ^ 2 := by
  constructor
  · simp [periodicSheetTube]
  · rw [periodicMixedEnergy_on_sheet]
    norm_num [periodicSheetPoint]

/-- At the same tube boundary point the sheet's vertical normal coordinate
has zero derivative. The zero-section derivative at `(0,0)` has unit
vertical component; therefore its inverse-Jacobian certificate cannot be
extended to this whole physical tube by a zero-section argument. -/
theorem periodicSheetTube_boundary_verticalDerivative_zero :
    periodicMixedForwardDerivative ((0 : ℝ), (1 / 2 : ℝ)) (0, 1) = (0, 0) := by
  unfold periodicMixedForwardDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> norm_num

end
end VPSP.N2PeriodicOffFibrePhysicalEnvelope20260926

#print axioms VPSP.N2PeriodicOffFibrePhysicalEnvelope20260926.periodicSheetTube_energy_ge_quarter_normal_sq
#print axioms VPSP.N2PeriodicOffFibrePhysicalEnvelope20260926.periodicPosteriorDensity_sheetTube_le_weightedNormalGaussian
#print axioms VPSP.N2PeriodicOffFibrePhysicalEnvelope20260926.periodicSheetTube_frozenNormalEnergy_strict_gap
#print axioms VPSP.N2PeriodicOffFibrePhysicalEnvelope20260926.periodicSheetTube_boundary_verticalDerivative_zero
