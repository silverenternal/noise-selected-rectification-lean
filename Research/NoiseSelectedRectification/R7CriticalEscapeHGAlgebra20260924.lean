import Research.NoiseSelectedRectification.R7CriticalEquation17LikeDensity20260924

namespace VPSP.R7CriticalEscapeHGAlgebra20260924

open scoped ENNReal
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7FullPosteriorEscapeReferenceDensity20260924
open VPSP.R7CriticalEquation17LikeDensity20260924
open VPSP.R7FullPosteriorCriticalNormalMarginal20260924
open VPSP.R7LogTailScalarEquation49Normalizer
noncomputable section

def criticalEscapeH (u : ℝ) : ℝ := (1 - Real.exp (-u)) ^ (-((1 : ℝ) / 2))
def criticalEscapeG (u : ℝ) : ℝ := Real.exp u - 1 - u
def criticalEscapeSoftCutoff (L u : ℝ) : ℝ :=
  (1 + (Real.exp (-criticalEscapeG u / 2) / Real.exp (-L)) ^ 2) ^
    (-((1 : ℝ) / 2))
def criticalEscapeDsoft (x : ℝ) : ℝ := (1 + Real.exp x) ^ (-((1 : ℝ) / 2))

lemma criticalEscapeDsoft_eq_inv_sqrt (x : ℝ) :
    criticalEscapeDsoft x = (Real.sqrt (1 + Real.exp x))⁻¹ := by
  unfold criticalEscapeDsoft
  rw [show -((1 : ℝ) / 2) = -(1 / (2 : ℝ)) by ring, Real.rpow_neg (by positivity)]
  rw [← Real.sqrt_eq_rpow]

lemma sqrt_one_add_exp_eq_exp_half_mul_sqrt_one_add_exp_neg (x : ℝ) :
    Real.sqrt (1 + Real.exp x) = Real.exp (x / 2) * Real.sqrt (1 + Real.exp (-x)) := by
  have hs : (Real.sqrt (1 + Real.exp x)) ^ 2 =
      (Real.exp (x / 2) * Real.sqrt (1 + Real.exp (-x))) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    rw [show (Real.exp (x / 2)) ^ 2 = Real.exp x by
      rw [pow_two, ← Real.exp_add]; congr 1; ring]
    rw [Real.exp_neg]
    field_simp
    ring
  have hl : 0 ≤ Real.sqrt (1 + Real.exp x) := Real.sqrt_nonneg _
  have hr : 0 ≤ Real.exp (x / 2) * Real.sqrt (1 + Real.exp (-x)) :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  nlinarith

/-- The critical soft cutoff obeys the exact reflection identity. -/
lemma criticalEscapeDsoft_reflection (x : ℝ) :
    Real.exp (-x / 2) * criticalEscapeDsoft (-x) = criticalEscapeDsoft x := by
  rw [criticalEscapeDsoft_eq_inv_sqrt, criticalEscapeDsoft_eq_inv_sqrt]
  rw [sqrt_one_add_exp_eq_exp_half_mul_sqrt_one_add_exp_neg]
  field_simp

/-- The phase soft cutoff is the reflected critical soft cutoff at its
finite-parameter phase coordinate. -/
lemma criticalEscapeSoftCutoff_eq_dsoft_neg_phase (L u : ℝ) :
    criticalEscapeSoftCutoff L u =
      criticalEscapeDsoft (-(criticalEscapeG u - 2 * L)) := by
  unfold criticalEscapeSoftCutoff criticalEscapeDsoft
  congr 2
  rw [div_pow]
  rw [← Real.exp_nat_mul]
  rw [← Real.exp_nat_mul]
  rw [← Real.exp_sub]
  congr 1
  ring

/-- Reflection converts the phase soft cutoff into the positive `Dsoft`
coordinate. -/
lemma criticalEscapeSoftCutoff_reflected (L u : ℝ) :
    Real.exp (-(criticalEscapeG u - 2 * L) / 2) *
        criticalEscapeSoftCutoff L u =
      criticalEscapeDsoft (criticalEscapeG u - 2 * L) := by
  rw [criticalEscapeSoftCutoff_eq_dsoft_neg_phase]
  exact criticalEscapeDsoft_reflection _

/-- A per-sign critical escape density in `K`-normalized, phase/soft-cutoff
form. The explicit `h` definition is retained for the subsequent real
Jacobian cancellation; this first exact bridge keeps the checked Jacobian
product factored. -/
noncomputable def criticalEscapeHGDensity (L A : ℝ) : EscapeSign × ℝ → ENNReal :=
  fun z => if 0 < z.2 then
    ENNReal.ofReal (A * Real.exp (A * z.2) /
      (2 * Real.sqrt (Real.exp (A * z.2) - 1))) *
    (ENNReal.ofReal (Real.exp (-L) / Real.sqrt (2 * Real.pi) *
      scalarEquation49K L ((1 : ℝ) / 2)))⁻¹ *
    ENNReal.ofReal (Real.exp (-(Real.exp (A * z.2) - 1) / 2) /
      Real.sqrt (2 * Real.pi)) *
    ENNReal.ofReal (criticalEscapeSoftCutoff L (A * z.2)) else 0

lemma scalarPolynomialPhaseCoefficientSq_critical_exp_sub_one_eq_phase
    (u : ℝ) :
    scalarPolynomialPhaseCoefficientSq ((1 : ℝ) / 2) (Real.exp u - 1) =
      Real.exp (-criticalEscapeG u / 2) := by
  unfold scalarPolynomialPhaseCoefficientSq criticalEscapeG
  rw [show 1 + (Real.exp u - 1) = Real.exp u by ring]
  rw [Real.rpow_def_of_pos (Real.exp_pos _)]
  rw [Real.log_exp]
  rw [← Real.exp_add]
  congr 1
  ring

theorem criticalEquation17LikeDensity_eq_criticalEscapeHGDensity
    (L A : ℝ) (s : EscapeSign) (r : ℝ) (hr : 0 < r) :
    criticalEquation17LikeDensity L A (s, r) = criticalEscapeHGDensity L A (s, r) := by
  unfold criticalEquation17LikeDensity criticalEscapeHGDensity
  simp only [hr, if_pos]
  have hp : Real.exp (-(Real.exp (A * r) - 1) / 2) *
      Real.sqrt (1 + (Real.exp (A * r) - 1)) =
      Real.exp (-criticalEscapeG (A * r) / 2) := by
    rw [← scalarPolynomialPhaseCoefficientSq_critical_eq_manuscript]
    exact scalarPolynomialPhaseCoefficientSq_critical_exp_sub_one_eq_phase (A * r)
  rw [hp]
  rfl

end
end VPSP.R7CriticalEscapeHGAlgebra20260924

#print axioms VPSP.R7CriticalEscapeHGAlgebra20260924.sqrt_one_add_exp_eq_exp_half_mul_sqrt_one_add_exp_neg
#print axioms VPSP.R7CriticalEscapeHGAlgebra20260924.criticalEscapeDsoft_reflection
#print axioms VPSP.R7CriticalEscapeHGAlgebra20260924.criticalEscapeSoftCutoff_eq_dsoft_neg_phase
#print axioms VPSP.R7CriticalEscapeHGAlgebra20260924.criticalEscapeSoftCutoff_reflected
#print axioms VPSP.R7CriticalEscapeHGAlgebra20260924.criticalEquation17LikeDensity_eq_criticalEscapeHGDensity
