import Mathlib

/-!
# Integrability of the three-piece compact-separation envelope

For `0 ≤ L ≤ 2`, this module records only the finite Lebesgue mass of the
explicit three-piece, separation-independent envelope.  It intentionally
contains no pointwise domination statement.
-/

namespace VPSP.R4CompactSeparationEnvelopeIntegrability20260924

noncomputable section

open MeasureTheory Set

/-- The bounded central part of the compact-separation envelope. -/
def compactMiddleEnvelope (α y : ℝ) : ℝ :=
  (3 : ℝ) ^ α * (Icc (-1 : ℝ) 3).indicator (fun _ : ℝ => 1) y

/-- The negative tail of the compact-separation envelope. -/
def compactLeftEnvelope (m n : ℕ) (α y : ℝ) : ℝ :=
  (Iio (-1 : ℝ)).indicator
    (fun y : ℝ => |y| ^ α * Real.exp (-(y ^ (2 * (m + n))) / 2)) y

/-- The positive tail of the compact-separation envelope. -/
def compactRightEnvelope (m n : ℕ) (α y : ℝ) : ℝ :=
  (Ioi (3 : ℝ)).indicator
    (fun y : ℝ => |y| ^ α *
      Real.exp (-(y ^ (2 * (m + n)) / (2 * 3 ^ (2 * n))))) y

/-- The explicit three-piece envelope, independent of the separation `L`. -/
def compactEnvelope (m n : ℕ) (α y : ℝ) : ℝ :=
  compactMiddleEnvelope α y + compactLeftEnvelope m n α y + compactRightEnvelope m n α y

private theorem integrable_positive_tail {m n : ℕ} {α b : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => |y| ^ α * Real.exp (-b * y ^ (2 * (m + n : ℕ))))
      (Ioi 0) volume := by
  have hp : (1 : ℝ) ≤ 2 * ((m + n : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * (m + n) by omega)
  have hα' : -1 < α := by linarith
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (2 * (m + n : ℕ) : ℝ)) (s := α) (hs := hα') hp hb
  refine hbase.congr_fun (fun y hy => ?_) measurableSet_Ioi
  rw [abs_of_pos hy, ← Real.rpow_natCast (x := y) (n := 2 * (m + n : ℕ))]
  push_cast
  norm_num [Nat.cast_add]

private theorem integrable_compactLeftEnvelope {m n : ℕ} {α : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α) :
    Integrable (compactLeftEnvelope m n α) volume := by
  have hpositive := integrable_positive_tail (m := m) (n := n) (α := α)
    (b := (1 / 2 : ℝ)) hm hn hα (by norm_num)
  have hnegative :=
    (MeasurePreserving.integrableOn_comp_preimage
      (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding).2 hpositive
  rw [show (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext; simp] at hnegative
  have hnegative' : IntegrableOn
      (fun y : ℝ => |y| ^ α * Real.exp (-(y ^ (2 * (m + n))) / 2))
      (Iio 0) volume := by
    convert hnegative using 1
    funext y
    simp only [Function.comp_apply, abs_neg]
    rw [show (-y) ^ (2 * (m + n)) = y ^ (2 * (m + n)) by
      rw [Even.neg_pow (even_two_mul (m + n))]]
    congr 2
    ring
  have htail := hnegative'.mono_set (show Iio (-1 : ℝ) ⊆ Iio (0 : ℝ) by
    intro y hy
    change y < -1 at hy
    change y < 0
    linarith)
  change Integrable ((Iio (-1 : ℝ)).indicator (fun y : ℝ => |y| ^ α *
    Real.exp (-(y ^ (2 * (m + n))) / 2))) volume
  exact htail.integrable_indicator measurableSet_Iio

private theorem integrable_compactRightEnvelope {m n : ℕ} {α : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α) :
    Integrable (compactRightEnvelope m n α) volume := by
  have htail := integrable_positive_tail (m := m) (n := n) (α := α)
    (b := (2 * 3 ^ (2 * n : ℕ) : ℝ)⁻¹) hm hn hα (by positivity)
  have htail3 := htail.mono_set (show Ioi (3 : ℝ) ⊆ Ioi 0 by
    intro y hy
    exact lt_trans (show (0 : ℝ) < 3 by norm_num) hy)
  change Integrable ((Ioi (3 : ℝ)).indicator (fun y : ℝ => |y| ^ α *
    Real.exp (-(y ^ (2 * (m + n)) / (2 * 3 ^ (2 * n)))))) volume
  apply Integrable.congr (htail3.integrable_indicator measurableSet_Ioi)
  filter_upwards [] with y
  by_cases hy : y ∈ Ioi (3 : ℝ)
  · simp only [indicator_of_mem hy]
    rw [show -(y ^ (2 * (m + n)) / (2 * 3 ^ (2 * n))) =
      -((2 * 3 ^ (2 * n : ℕ) : ℝ)⁻¹) * y ^ (2 * (m + n : ℕ)) by field_simp]
  · simp only [indicator_of_notMem hy]

/-- The compact central term has finite Lebesgue mass. -/
theorem integrable_compactMiddleEnvelope (α : ℝ) :
    Integrable (compactMiddleEnvelope α) volume := by
  have hcompact : Integrable
      ((Icc (-1 : ℝ) 3).indicator (fun _ : ℝ => (1 : ℝ))) volume := by
    exact (integrableOn_const (s := Icc (-1 : ℝ) 3) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  unfold compactMiddleEnvelope
  exact hcompact.const_mul _

/-- The three explicit compact-separation pieces form an integrable envelope. -/
theorem integrable_compactEnvelope {m n : ℕ} {α : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α) :
    Integrable (compactEnvelope m n α) volume := by
  change Integrable (compactMiddleEnvelope α + compactLeftEnvelope m n α +
    compactRightEnvelope m n α) volume
  exact ((integrable_compactMiddleEnvelope α).add
    (integrable_compactLeftEnvelope hm hn hα)).add
      (integrable_compactRightEnvelope hm hn hα)

#print axioms integrable_compactEnvelope

end

end VPSP.R4CompactSeparationEnvelopeIntegrability20260924
