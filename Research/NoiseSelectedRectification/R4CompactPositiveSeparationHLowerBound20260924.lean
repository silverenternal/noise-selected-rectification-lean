import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelIntegrability20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedTwoRootHLowerBoundAtom20260924

/-!
# Compact positive-separation lower bound for the R4 normalizer

For `0 ≤ L ≤ 2`, the fixed interval `[0,1]` has a parameter-independent
pointwise kernel floor.  This supplies a compact-cylinder denominator floor,
including the fused endpoint `L = 0`.
-/

namespace VPSP.R4CompactPositiveSeparationHLowerBound20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedAlgebraicKernelIntegrability20260924
open VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924

/-- The explicit compact-cylinder floor coming from the witness interval
`[0,1]`. -/
def compactHFloor (n : ℕ) : ℝ :=
  Real.exp (-(2 : ℝ) ^ (2 * n) / 2)

lemma phase_le_compactHFloorExponent {m n : ℕ} {L y : ℝ}
    (hL0 : 0 ≤ L) (hL2 : L ≤ 2) (hy : y ∈ Icc (0 : ℝ) 1) :
    y ^ (2 * m) * (y - L) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * n) := by
  have hyPow : y ^ (2 * m) ≤ 1 := by
    exact pow_le_one₀ hy.1 hy.2
  have hsubAbs : |y - L| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have hremotePow : (y - L) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * n) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg (y - L)) hsubAbs (2 * n)
    have heven : Even (2 * n) := ⟨n, by omega⟩
    calc
      (y - L) ^ (2 * n) = |y - L| ^ (2 * n) := by
        rw [← abs_pow, abs_of_nonneg (heven.pow_nonneg _)]
      _ ≤ (2 : ℝ) ^ (2 * n) := hpow
  have hremoteNonneg : 0 ≤ (y - L) ^ (2 * n) := by
    exact (Even.pow_nonneg ⟨n, by omega⟩ _)
  calc
    y ^ (2 * m) * (y - L) ^ (2 * n) ≤ 1 * (y - L) ^ (2 * n) :=
      mul_le_mul_of_nonneg_right hyPow hremoteNonneg
    _ ≤ 1 * (2 : ℝ) ^ (2 * n) := by
      exact mul_le_mul_of_nonneg_left hremotePow zero_le_one
    _ = (2 : ℝ) ^ (2 * n) := one_mul _

/-- On the fixed witness interval, the literal kernel has the explicit floor
uniformly over `0 ≤ L ≤ 2`. -/
lemma compactHFloor_le_h_on_Icc_zero_one {m n : ℕ} {L y : ℝ}
    (hL0 : 0 ≤ L) (hL2 : L ≤ 2) (hy : y ∈ Icc (0 : ℝ) 1) :
    compactHFloor n ≤ h m n L y := by
  unfold compactHFloor h
  apply Real.exp_le_exp.mpr
  have hphase := phase_le_compactHFloorExponent (m := m) (n := n) hL0 hL2 hy
  linarith

private lemma integral_const_Icc_zero_one (c : ℝ) :
    ∫ _ : ℝ, c ∂(volume.restrict (Icc (0 : ℝ) 1)) = c := by
  rw [integral_const, measureReal_restrict_apply_univ]
  change (volume (Icc (0 : ℝ) 1)).toReal * c = c
  rw [Real.volume_Icc, ENNReal.toReal_ofReal]
  · norm_num
  · norm_num

/-- The literal normalizer has one positive lower floor on the full compact
separation interval `[0,2]`. -/
theorem compactHFloor_le_H {m n : ℕ} {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL0 : 0 ≤ L) (hL2 : L ≤ 2) :
    compactHFloor n ≤ H m n L := by
  have hconst : Integrable (fun _ : ℝ => compactHFloor n)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hfinite : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    exact integrableOn_const hfinite
  have hh : Integrable (h m n L) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (integrable_h hm hn L).restrict
  have hrestricted : compactHFloor n ≤
      ∫ y : ℝ, h m n L y ∂(volume.restrict (Icc (0 : ℝ) 1)) := by
    calc
      compactHFloor n = ∫ _ : ℝ, compactHFloor n ∂(volume.restrict (Icc (0 : ℝ) 1)) :=
        (integral_const_Icc_zero_one _).symm
      _ ≤ ∫ y : ℝ, h m n L y ∂(volume.restrict (Icc (0 : ℝ) 1)) := by
        apply integral_mono_ae hconst hh
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        exact compactHFloor_le_h_on_Icc_zero_one hL0 hL2 hy
  have hfull :
      (∫ y : ℝ, h m n L y ∂(volume.restrict (Icc (0 : ℝ) 1))) ≤
        ∫ y : ℝ, h m n L y := by
    apply integral_mono_measure Measure.restrict_le_self
    · filter_upwards [] with y
      exact h_nonneg m n L y
    · exact integrable_h hm hn L
  exact hrestricted.trans hfull

lemma compactHFloor_pos (n : ℕ) : 0 < compactHFloor n := by
  unfold compactHFloor
  exact Real.exp_pos _

#print axioms phase_le_compactHFloorExponent
#print axioms compactHFloor_le_h_on_Icc_zero_one
#print axioms compactHFloor_le_H

end
end VPSP.R4CompactPositiveSeparationHLowerBound20260924
