import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPrelude20260924

/-!
# Left-root neighbourhood geometry for the R4 algebraic kernel

For large positive separation, this module records the explicit shrinking
neighbourhood of the left contact.  It is only its pointwise geometry and
positive Lebesgue measure; no kernel lower integral or display-(13) assembly
is asserted.
-/

namespace VPSP.R4BranchAdaptedLeftRootNeighborhoodAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924

/-- The order-sensitive radius of the root-zero neighbourhood. -/
def leftRootRadius (m n : ℕ) (L : ℝ) : ℝ := L ^ (-(n : ℝ) / m)

/-- The explicit closed root-zero neighbourhood. -/
def leftRootWindow (m n : ℕ) (L : ℝ) : Set ℝ :=
  Icc (-(leftRootRadius m n L)) (leftRootRadius m n L)

theorem leftRootRadius_pos {m n : ℕ} {L : ℝ} (hL : 0 < L) :
    0 < leftRootRadius m n L := by
  exact Real.rpow_pos_of_pos hL _

/-- At separation at least two, the shrinking left-root radius is at most one.
The positive order of `m` makes its exponent nonpositive. -/
theorem leftRootRadius_le_one {m n : ℕ} {L : ℝ} (hm : 0 < m) (hL : 2 ≤ L) :
    leftRootRadius m n L ≤ 1 := by
  unfold leftRootRadius
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · linarith
  · have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) hm'.le

/-- Raising the left-root radius to the even left contact order exactly
produces the reciprocal remote-order scale. -/
theorem leftRootRadius_even_pow {m n : ℕ} {L : ℝ} (hm : 0 < m) (hL : 0 ≤ L) :
    leftRootRadius m n L ^ (2 * m) = L ^ (-(2 * n : ℝ)) := by
  unfold leftRootRadius
  rw [← Real.rpow_mul_natCast hL (-(n : ℝ) / m) (2 * m)]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  push_cast
  field_simp

/-- Points in the explicit window have the stated scaled distance from the
left contact. -/
theorem abs_le_leftRootRadius_of_mem {m n : ℕ} {L y : ℝ}
    (hy : y ∈ leftRootWindow m n L) : |y| ≤ leftRootRadius m n L := by
  exact abs_le.mpr hy

/-- On the left-root window at `L ≥ 2`, the remote contact is no farther than
`3L/2`. -/
theorem abs_sub_le_three_halves_mul_on_leftRootWindow {m n : ℕ} {L y : ℝ}
    (hm : 0 < m) (hL : 2 ≤ L) (hy : y ∈ leftRootWindow m n L) :
    |y - L| ≤ (3 : ℝ) * L / 2 := by
  have hrpos : 0 < leftRootRadius m n L :=
    leftRootRadius_pos (by linarith)
  have hrle : leftRootRadius m n L ≤ 1 := leftRootRadius_le_one hm hL
  have hylo : -leftRootRadius m n L ≤ y := hy.1
  have hyhi : y ≤ leftRootRadius m n L := hy.2
  have hnonpos : y - L ≤ 0 := by linarith
  rw [abs_of_nonpos hnonpos]
  nlinarith

/-- The literal algebraic phase is uniformly bounded on the scaled left-root
window. -/
theorem leftRootWindow_phase_le {m n : ℕ} {L y : ℝ}
    (hm : 0 < m) (hL : 2 ≤ L) (hy : y ∈ leftRootWindow m n L) :
    y ^ (2 * m) * (y - L) ^ (2 * n) ≤ (3 / 2 : ℝ) ^ (2 * n) := by
  have hLpos : 0 < L := by linarith
  have hLnonneg : 0 ≤ L := hLpos.le
  have hzeroabs : |y| ≤ leftRootRadius m n L :=
    abs_le_leftRootRadius_of_mem hy
  have hremoteabs : |y - L| ≤ (3 : ℝ) * L / 2 :=
    abs_sub_le_three_halves_mul_on_leftRootWindow hm hL hy
  have hrnonneg : 0 ≤ leftRootRadius m n L :=
    (leftRootRadius_pos hLpos).le
  have hremoteNonneg : 0 ≤ (3 : ℝ) * L / 2 := by positivity
  have hzeroPow : y ^ (2 * m) ≤ leftRootRadius m n L ^ (2 * m) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg y) hzeroabs (2 * m)
    have heven : Even (2 * m) := ⟨m, by omega⟩
    calc
      y ^ (2 * m) = |y| ^ (2 * m) := by
        rw [← abs_pow, abs_of_nonneg (heven.pow_nonneg y)]
      _ ≤ leftRootRadius m n L ^ (2 * m) := hpow
  have hremotePow : (y - L) ^ (2 * n) ≤ ((3 : ℝ) * L / 2) ^ (2 * n) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg (y - L)) hremoteabs (2 * n)
    have heven : Even (2 * n) := ⟨n, by omega⟩
    calc
      (y - L) ^ (2 * n) = |y - L| ^ (2 * n) := by
        rw [← abs_pow, abs_of_nonneg (heven.pow_nonneg (y - L))]
      _ ≤ ((3 : ℝ) * L / 2) ^ (2 * n) := hpow
  have hproduct := mul_le_mul hzeroPow hremotePow
    (Even.pow_nonneg ⟨n, by omega⟩ (y - L)) (pow_nonneg hrnonneg _)
  calc
    y ^ (2 * m) * (y - L) ^ (2 * n) ≤
        leftRootRadius m n L ^ (2 * m) * ((3 : ℝ) * L / 2) ^ (2 * n) := hproduct
    _ = (3 / 2 : ℝ) ^ (2 * n) := by
      rw [leftRootRadius_even_pow hm hLnonneg]
      have hfactor : (3 : ℝ) * L / 2 = (3 / 2 : ℝ) * L := by ring
      rw [hfactor, mul_pow, ← Real.rpow_natCast L (2 * n)]
      calc
        L ^ (-(2 * n : ℝ)) * ((3 / 2 : ℝ) ^ (2 * n) * L ^ (↑(2 * n) : ℝ)) =
            (L ^ (-(2 * n : ℝ)) * L ^ (↑(2 * n) : ℝ)) * (3 / 2 : ℝ) ^ (2 * n) := by
              ring
        _ = (3 / 2 : ℝ) ^ (2 * n) := by
              rw [← Real.rpow_add hLpos]
              norm_num

/-- The literal kernel has the manuscript's order-sensitive pointwise floor
on the left-root window. -/
theorem leftRootWindow_kernel_lower {m n : ℕ} {L y : ℝ}
    (hm : 0 < m) (hL : 2 ≤ L) (hy : y ∈ leftRootWindow m n L) :
    Real.exp (-((3 / 2 : ℝ) ^ (2 * n)) / 2) ≤ h m n L y := by
  unfold h
  apply Real.exp_le_exp.mpr
  have hphase := leftRootWindow_phase_le hm hL hy
  linarith

/-- The left-root window has strictly positive Lebesgue measure at every
positive separation. -/
theorem volume_leftRootWindow_pos {m n : ℕ} {L : ℝ} (hL : 0 < L) :
    0 < volume (leftRootWindow m n L) := by
  rw [leftRootWindow, Real.volume_Icc]
  have hr : 0 < leftRootRadius m n L := leftRootRadius_pos hL
  exact ENNReal.ofReal_pos.mpr (by linarith)

#print axioms leftRootRadius_pos
#print axioms leftRootRadius_le_one
#print axioms abs_le_leftRootRadius_of_mem
#print axioms abs_sub_le_three_halves_mul_on_leftRootWindow
#print axioms leftRootRadius_even_pow
#print axioms leftRootWindow_phase_le
#print axioms leftRootWindow_kernel_lower
#print axioms volume_leftRootWindow_pos

end
end VPSP.R4BranchAdaptedLeftRootNeighborhoodAtom20260924
