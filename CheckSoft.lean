import Research.NoiseSelectedRectification.R7MatrixSoftCutoffLeanAtom
import Mathlib
namespace Test
noncomputable section
open Matrix
open VPSP.R7MatrixSoftCutoffLeanAtom

def A1 (b:ℝ) : Matrix (Fin 1) (Fin 1) ℝ := diagonal (fun _ => b)
def literalD (b s : ℝ) : ℝ :=
  (Real.sqrt ((1 + Real.exp s • ((A1 b).transpose * A1 b)⁻¹).det))⁻¹

example (b s:ℝ) : literalD b s = spectralSoftCutoff s ((b^2)⁻¹) := by
  unfold literalD A1 spectralSoftCutoff
  simp
  congr 3
  rw [← inv_pow]
  ring

example {b s : ℝ} (hb : b ≠ 0) :
  literalD b s ≤ |b| * Real.exp (-s / 2) := by
  rw [show literalD b s = spectralSoftCutoff s ((b^2)⁻¹) by
    unfold literalD A1 spectralSoftCutoff
    simp
    congr 3
    rw [← inv_pow]
    ring]
  have hinvSq : b⁻¹ ^ 2 = (b^2)⁻¹ := by rw [← inv_pow]
  have hpos : 0 < (b^2)⁻¹ := by
    rw [← hinvSq]
    exact sq_pos_of_ne_zero (inv_ne_zero hb)
  have h := spectralSoftCutoff_sq_mul_exp_mul_le_one (s:=s) hpos
  have hbsq : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hexp : Real.exp s * Real.exp (-s) = 1 := by
    calc
      Real.exp s * Real.exp (-s) = Real.exp (s + -s) := by rw [← Real.exp_add]
      _ = Real.exp 0 := by congr 1 <;> ring
      _ = 1 := Real.exp_zero
  have hsquared : (spectralSoftCutoff s ((b^2)⁻¹))^2 * Real.exp s ≤ b^2 := by
    change (spectralSoftCutoff s ((b^2)⁻¹))^2 * (Real.exp s * (b^2)⁻¹) ≤ 1 at h
    have hdiv : (spectralSoftCutoff s ((b^2)⁻¹))^2 * Real.exp s / b^2 ≤ 1 := by
      convert h using 1 <;> field_simp [hbsq] <;> ring
    simpa using (div_le_iff₀ (sq_pos_of_ne_zero hb)).mp hdiv
  have hmain : (spectralSoftCutoff s ((b^2)⁻¹)) ^ 2 ≤ b^2 * Real.exp (-s) := by
    calc
      (spectralSoftCutoff s ((b^2)⁻¹)) ^ 2 =
          (spectralSoftCutoff s ((b^2)⁻¹)) ^ 2 * (Real.exp s * Real.exp (-s)) := by rw [hexp, mul_one]
      _ = ((spectralSoftCutoff s ((b^2)⁻¹)) ^ 2 * Real.exp s) * Real.exp (-s) := by ring
      _ ≤ b^2 * Real.exp (-s) := mul_le_mul_of_nonneg_right hsquared (Real.exp_pos _).le
  have hrhs : (|b| * Real.exp (-s / 2)) ^ 2 = b^2 * Real.exp (-s) := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hrhs] at hmain
  have hleft : 0 ≤ spectralSoftCutoff s ((b^2)⁻¹) := spectralSoftCutoff_nonneg hpos.le
  have hright : 0 ≤ |b| * Real.exp (-s / 2) := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  nlinarith
end
end Test
