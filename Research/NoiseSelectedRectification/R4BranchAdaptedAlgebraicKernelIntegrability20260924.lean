import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPrelude20260924

/-!
# Integrability of the R4 moving algebraic kernel

For positive contact orders, the literal two-contact kernel is Lebesgue
integrable.  The proof uses a compact central interval and the explicit
Gaussian tail majorant outside `|y| ≥ |l| + 1`.
-/

namespace VPSP.R4BranchAdaptedAlgebraicKernelIntegrability20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924

private lemma sq_le_even_pow_of_one_le_abs {x : ℝ} {k : ℕ}
    (hk : 0 < k) (hx : 1 ≤ |x|) : x ^ 2 ≤ x ^ (2 * k) := by
  have heven : Even (2 * k) := ⟨k, by omega⟩
  have hpow : |x| ^ 2 ≤ |x| ^ (2 * k) := by
    apply pow_le_pow_right₀ hx
    omega
  calc
    x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ ≤ |x| ^ (2 * k) := hpow
    _ = x ^ (2 * k) := by rw [← abs_pow, abs_of_nonneg (heven.pow_nonneg x)]

private lemma one_le_even_pow_of_one_le_abs {x : ℝ} {k : ℕ}
    (_hk : 0 < k) (hx : 1 ≤ |x|) : 1 ≤ x ^ (2 * k) := by
  have heven : Even (2 * k) := ⟨k, by omega⟩
  rw [← abs_of_nonneg (heven.pow_nonneg x), abs_pow]
  exact one_le_pow₀ hx

/-- Outside the two contacts, the positive-order algebraic kernel has a
fixed Gaussian tail majorant. -/
theorem h_le_gaussian_on_tail {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (l y : ℝ) (hy : |l| + 1 ≤ |y|) :
    h m n l y ≤ Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
  have hyone : 1 ≤ |y| := le_trans (by linarith [abs_nonneg l]) hy
  have hyl : 1 ≤ |y - l| := by
    calc
      1 ≤ |y| - |l| := by linarith
      _ ≤ |y - l| := by
        have htriangle : |y| ≤ |y - l| + |l| := by
          calc
            |y| = |(y - l) + l| := by
              congr 1
              ring
            _ ≤ |y - l| + |l| := abs_add_le (y - l) l
        linarith
  unfold h
  apply Real.exp_le_exp.mpr
  have hyPow := sq_le_even_pow_of_one_le_abs hm hyone
  have hylPow := one_le_even_pow_of_one_le_abs hn hyl
  have hneven : Even (2 * n) := ⟨n, by omega⟩
  nlinarith [mul_le_mul_of_nonneg hyPow (hneven.pow_nonneg (y - l))]

/-- The Gaussian majorant proves integrability on the explicit outside set. -/
theorem integrableOn_h_outside {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (l : ℝ) : IntegrableOn (h m n l) {y | |l| + 1 ≤ |y|} volume := by
  have hbase : IntegrableOn (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2))
      {y | |l| + 1 ≤ |y|} volume :=
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).integrableOn
  have hs : MeasurableSet {y : ℝ | |l| + 1 ≤ |y|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  apply Integrable.mono' hbase
  · unfold h
    fun_prop
  · filter_upwards [ae_restrict_mem hs] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (h_nonneg m n l y)]
    exact h_le_gaussian_on_tail hm hn l y hy

/-- The literal moving algebraic kernel has finite Lebesgue mass at every
fixed separation when both contact orders are positive. -/
theorem integrable_h {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (l : ℝ) :
    Integrable (h m n l) volume := by
  let R : ℝ := |l| + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [abs_nonneg l]
  have hcont : Continuous (h m n l) := by
    unfold h
    fun_prop
  have hcompact : IntegrableOn (h m n l) (Icc (-R) R) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hout : IntegrableOn (h m n l) {y | R ≤ |y|} volume := by
    simpa only [R] using integrableOn_h_outside hm hn l
  have hcover : {y : ℝ | R ≤ |y|} ∪ Icc (-R) R = Set.univ := by
    ext y
    simp only [mem_union, mem_setOf_eq, mem_Icc, mem_univ, iff_true]
    by_cases hy : R ≤ |y|
    · exact Or.inl hy
    · right
      have hy' : |y| < R := lt_of_not_ge hy
      constructor <;> linarith [le_abs_self y, neg_le_abs y]
  rw [← integrableOn_univ, ← hcover]
  exact (integrableOn_union).2 ⟨hout, hcompact⟩

#print axioms h_le_gaussian_on_tail
#print axioms integrableOn_h_outside
#print axioms integrable_h

end
end VPSP.R4BranchAdaptedAlgebraicKernelIntegrability20260924
