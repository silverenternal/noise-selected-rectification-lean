import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPrelude20260924

/-!
# Right-root neighbourhood geometry for the R4 algebraic kernel

For large positive separation, this module records the explicit shrinking
neighbourhood of the right contact `L`.  Its local displacement has order
`n`, so the reciprocal radius and the kernel floor exchange `m` and `n`
relative to the left-root atom.  It contains only pointwise geometry and
positive Lebesgue measure; no restricted kernel integral or display-(13)
assembly is asserted.
-/

namespace VPSP.R4BranchAdaptedRightRootNeighborhoodAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924

/-- The order-sensitive radius of the neighbourhood of the contact `L`. -/
def rightRootRadius (m n : ℕ) (L : ℝ) : ℝ := L ^ (-(m : ℝ) / n)

/-- The explicit closed root-zero neighbourhood centred at `L`. -/
def rightRootWindow (m n : ℕ) (L : ℝ) : Set ℝ :=
  Icc (L - rightRootRadius m n L) (L + rightRootRadius m n L)

theorem rightRootRadius_pos {m n : ℕ} {L : ℝ} (hL : 0 < L) :
    0 < rightRootRadius m n L := by
  exact Real.rpow_pos_of_pos hL _

/-- At separation at least two, the shrinking right-root radius is at most
one.  The positive order of `n` makes its exponent nonpositive. -/
theorem rightRootRadius_le_one {m n : ℕ} {L : ℝ} (hn : 0 < n) (hL : 2 ≤ L) :
    rightRootRadius m n L ≤ 1 := by
  unfold rightRootRadius
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · linarith
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) hn'.le

/-- Raising the right-root radius to the even right contact order exactly
produces the reciprocal remote-order scale. -/
theorem rightRootRadius_even_pow {m n : ℕ} {L : ℝ} (hn : 0 < n) (hL : 0 ≤ L) :
    rightRootRadius m n L ^ (2 * n) = L ^ (-(2 * m : ℝ)) := by
  unfold rightRootRadius
  rw [← Real.rpow_mul_natCast hL (-(m : ℝ) / n) (2 * n)]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  push_cast
  field_simp

/-- Points in the explicit window have the stated scaled distance from the
right contact. -/
theorem abs_sub_le_rightRootRadius_of_mem {m n : ℕ} {L y : ℝ}
    (hy : y ∈ rightRootWindow m n L) :
    |y - L| ≤ rightRootRadius m n L := by
  rw [rightRootWindow] at hy
  exact abs_le.mpr (by constructor <;> linarith [hy.1, hy.2])

/-- On the right-root window at `L ≥ 2`, the remote zero contact is no farther
than `3L/2`. -/
theorem abs_le_three_halves_mul_on_rightRootWindow {m n : ℕ} {L y : ℝ}
    (hn : 0 < n) (hL : 2 ≤ L) (hy : y ∈ rightRootWindow m n L) :
    |y| ≤ (3 : ℝ) * L / 2 := by
  have hrle : rightRootRadius m n L ≤ 1 := rightRootRadius_le_one hn hL
  have hylo : L - rightRootRadius m n L ≤ y := hy.1
  have hyhi : y ≤ L + rightRootRadius m n L := hy.2
  have hypos : 0 ≤ y := by linarith
  rw [abs_of_nonneg hypos]
  nlinarith

/-- The literal algebraic phase is uniformly bounded on the scaled right-root
window. -/
theorem rightRootWindow_phase_le {m n : ℕ} {L y : ℝ}
    (hn : 0 < n) (hL : 2 ≤ L) (hy : y ∈ rightRootWindow m n L) :
    y ^ (2 * m) * (y - L) ^ (2 * n) ≤ (3 / 2 : ℝ) ^ (2 * m) := by
  have hLpos : 0 < L := by linarith
  have hLnonneg : 0 ≤ L := hLpos.le
  have hlocalabs : |y - L| ≤ rightRootRadius m n L :=
    abs_sub_le_rightRootRadius_of_mem hy
  have hremoteabs : |y| ≤ (3 : ℝ) * L / 2 :=
    abs_le_three_halves_mul_on_rightRootWindow hn hL hy
  have hrnonneg : 0 ≤ rightRootRadius m n L :=
    (rightRootRadius_pos hLpos).le
  have hremoteNonneg : 0 ≤ (3 : ℝ) * L / 2 := by positivity
  have hremotePow : y ^ (2 * m) ≤ ((3 : ℝ) * L / 2) ^ (2 * m) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg y) hremoteabs (2 * m)
    have heven : Even (2 * m) := ⟨m, by omega⟩
    calc
      y ^ (2 * m) = |y| ^ (2 * m) := by
        rw [← abs_pow, abs_of_nonneg (heven.pow_nonneg y)]
      _ ≤ ((3 : ℝ) * L / 2) ^ (2 * m) := hpow
  have hlocalPow : (y - L) ^ (2 * n) ≤ rightRootRadius m n L ^ (2 * n) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg (y - L)) hlocalabs (2 * n)
    have heven : Even (2 * n) := ⟨n, by omega⟩
    calc
      (y - L) ^ (2 * n) = |y - L| ^ (2 * n) := by
        rw [← abs_pow, abs_of_nonneg (heven.pow_nonneg (y - L))]
      _ ≤ rightRootRadius m n L ^ (2 * n) := hpow
  have hproduct := mul_le_mul hremotePow hlocalPow
    (Even.pow_nonneg ⟨n, by omega⟩ (y - L)) (pow_nonneg hremoteNonneg _)
  calc
    y ^ (2 * m) * (y - L) ^ (2 * n) ≤
        ((3 : ℝ) * L / 2) ^ (2 * m) * rightRootRadius m n L ^ (2 * n) := hproduct
    _ = (3 / 2 : ℝ) ^ (2 * m) := by
      rw [rightRootRadius_even_pow hn hLnonneg]
      have hfactor : (3 : ℝ) * L / 2 = (3 / 2 : ℝ) * L := by ring
      rw [hfactor, mul_pow, ← Real.rpow_natCast L (2 * m)]
      calc
        ((3 / 2 : ℝ) ^ (2 * m) * L ^ (↑(2 * m) : ℝ)) * L ^ (-(2 * m : ℝ)) =
            (L ^ (↑(2 * m) : ℝ) * L ^ (-(2 * m : ℝ))) * (3 / 2 : ℝ) ^ (2 * m) := by
              ring
        _ = (3 / 2 : ℝ) ^ (2 * m) := by
              rw [← Real.rpow_add hLpos]
              norm_num

/-- The literal kernel has the order-sensitive pointwise floor on the
right-root window. -/
theorem rightRootWindow_kernel_lower {m n : ℕ} {L y : ℝ}
    (hn : 0 < n) (hL : 2 ≤ L) (hy : y ∈ rightRootWindow m n L) :
    Real.exp (-((3 / 2 : ℝ) ^ (2 * m)) / 2) ≤ h m n L y := by
  unfold h
  apply Real.exp_le_exp.mpr
  have hphase := rightRootWindow_phase_le hn hL hy
  linarith

/-- The right-root window has strictly positive Lebesgue measure at every
positive separation. -/
theorem volume_rightRootWindow_pos {m n : ℕ} {L : ℝ} (hL : 0 < L) :
    0 < volume (rightRootWindow m n L) := by
  rw [rightRootWindow, Real.volume_Icc]
  have hr : 0 < rightRootRadius m n L := rightRootRadius_pos hL
  exact ENNReal.ofReal_pos.mpr (by linarith)

#print axioms rightRootRadius_pos
#print axioms rightRootRadius_le_one
#print axioms abs_sub_le_rightRootRadius_of_mem
#print axioms abs_le_three_halves_mul_on_rightRootWindow
#print axioms rightRootRadius_even_pow
#print axioms rightRootWindow_phase_le
#print axioms rightRootWindow_kernel_lower
#print axioms volume_rightRootWindow_pos

end
end VPSP.R4BranchAdaptedRightRootNeighborhoodAtom20260924
