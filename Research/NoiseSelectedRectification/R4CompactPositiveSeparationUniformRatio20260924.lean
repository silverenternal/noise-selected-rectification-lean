import Mathlib
import Research.NoiseSelectedRectification.R4CompactEnvelopeDomination20260924
import Research.NoiseSelectedRectification.R4CompactPositiveSeparationHLowerBound20260924

/-!
# Compact positive-separation normalized weighted ratio for the R4 kernel

On `0 ≤ L ≤ 2`, the literal nearest-contact weighted numerator is bounded by
the integrable compact envelope, while the normalizer has its compact positive
floor.  This file records only that compact positive-separation ratio atom.
-/

namespace VPSP.R4CompactPositiveSeparationUniformRatio20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4CompactEnvelopeDomination20260924
open VPSP.R4CompactPositiveSeparationHLowerBound20260924
open VPSP.R4CompactSeparationEnvelopeIntegrability20260924
open VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924

/-- The nearest-contact distance is at most the distance to the zero contact.
This is the monotonicity bridge used for the compact numerator estimate. -/
lemma twoContactDistance_le_abs (L y : ℝ) :
    twoContactDistance L y ≤ |y| := by
  unfold twoContactDistance
  exact min_le_left _ _

/-- The compact envelope controls the literal nearest-contact weighted
numerator pointwise. -/
lemma twoContactDistance_rpow_mul_h_le_compactEnvelope
    {m n : ℕ} {α L y : ℝ} (hα : 0 ≤ α) (hL0 : 0 ≤ L) (hL2 : L ≤ 2) :
    twoContactDistance L y ^ α * h m n L y ≤ compactEnvelope m n α y := by
  have hd0 : 0 ≤ twoContactDistance L y := by
    unfold twoContactDistance
    exact le_min (abs_nonneg _) (abs_nonneg _)
  have hd : twoContactDistance L y ≤ |y| := twoContactDistance_le_abs L y
  have hweight : twoContactDistance L y ^ α ≤ |y| ^ α :=
    Real.rpow_le_rpow hd0 hd hα
  calc
    twoContactDistance L y ^ α * h m n L y ≤ |y| ^ α * h m n L y :=
      mul_le_mul_of_nonneg_right hweight (h_nonneg m n L y)
    _ ≤ compactEnvelope m n α y :=
      abs_rpow_mul_h_le_compactEnvelope hα hL0 hL2

/-- The compact envelope bounds the literal nearest-contact weighted
numerator after integration. -/
theorem integral_twoContactDistance_rpow_mul_h_le_integral_compactEnvelope
    {m n : ℕ} {α L : ℝ} (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α)
    (hL0 : 0 ≤ L) (hL2 : L ≤ 2) :
    (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) ≤
      ∫ y : ℝ, compactEnvelope m n α y := by
  have habs := integrable_abs_rpow_mul_h_of_compact_separation
    (m := m) (n := n) (α := α) (L := L) hm hn hα hL0 hL2
  have hweighted : Integrable (fun y : ℝ =>
      twoContactDistance L y ^ α * h m n L y) volume := by
    apply Integrable.mono' habs
    · apply Continuous.aestronglyMeasurable
      unfold twoContactDistance h
      fun_prop
    · filter_upwards [] with y
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · have hd0 : 0 ≤ twoContactDistance L y := by
          unfold twoContactDistance
          exact le_min (abs_nonneg _) (abs_nonneg _)
        exact mul_le_mul
          (Real.rpow_le_rpow hd0 (twoContactDistance_le_abs L y) hα)
          le_rfl (h_nonneg m n L y)
          (Real.rpow_nonneg (abs_nonneg y) α)
      · exact mul_nonneg
          (Real.rpow_nonneg (by
            unfold twoContactDistance
            exact le_min (abs_nonneg _) (abs_nonneg _)) α)
          (h_nonneg m n L y)
  exact integral_mono hweighted (integrable_compactEnvelope hm hn hα) (fun y =>
    twoContactDistance_rpow_mul_h_le_compactEnvelope hα hL0 hL2)

/-- For positive contact orders, the compact normalizer floor makes the
normalized nearest-contact weighted moment uniformly bounded on `0 ≤ L ≤ 2`.
-/
theorem normalized_twoContactDistance_rpow_mul_h_le_compactEnvelope_ratio
    {m n : ℕ} {α L : ℝ} (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α)
    (hL0 : 0 ≤ L) (hL2 : L ≤ 2) :
    (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) / H m n L ≤
      (∫ y : ℝ, compactEnvelope m n α y) / compactHFloor n := by
  have hnum := integral_twoContactDistance_rpow_mul_h_le_integral_compactEnvelope
    (m := m) (n := n) (α := α) (L := L) hm hn hα hL0 hL2
  have hfloor : compactHFloor n ≤ H m n L :=
    compactHFloor_le_H hm hn hL0 hL2
  have hfloor_pos : 0 < compactHFloor n := compactHFloor_pos n
  have hH_pos : 0 < H m n L := hfloor_pos.trans_le hfloor
  have henvelope_nonneg : 0 ≤ ∫ y : ℝ, compactEnvelope m n α y := by
    exact integral_nonneg fun y => by
      exact (mul_nonneg (Real.rpow_nonneg (abs_nonneg y) α)
        (h_nonneg m n L y)).trans
        (abs_rpow_mul_h_le_compactEnvelope hα hL0 hL2)
  exact (div_le_div_of_nonneg_right hnum hH_pos.le).trans
    (div_le_div_of_nonneg_left henvelope_nonneg hfloor_pos hfloor)

#print axioms twoContactDistance_le_abs
#print axioms twoContactDistance_rpow_mul_h_le_compactEnvelope
#print axioms integral_twoContactDistance_rpow_mul_h_le_integral_compactEnvelope
#print axioms normalized_twoContactDistance_rpow_mul_h_le_compactEnvelope_ratio

end

end VPSP.R4CompactPositiveSeparationUniformRatio20260924
