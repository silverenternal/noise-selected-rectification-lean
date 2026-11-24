import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftHalflineTransportAtom20260924

/-!
# Transformed profile behind the R4 left-halfline majorant

This is the first analytic atom after the left-halfline transport.  At the
scale `s = L^(n/m)`, the frozen-contact majorant becomes the fixed profile
`exp (-u^(2m) / (2 * 2^(2n)))`.  The file records that exact pointwise
identity and the integrability of the fixed profile.  It does not compare a
restricted kernel integral, supply a root lower mass, or assemble display
(13).
-/

namespace VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924

/-- The fixed profile obtained from the left midpoint majorant after the
`u = L^(n/m) y` dilation. -/
def leftTransformedMajorant (m n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-(u ^ (2 * m) / (2 : ℝ) ^ (2 * n)) / 2)

/-- The scale cancels the remote-contact power exactly. -/
theorem left_majorant_scaled_eq_transformed {m n : ℕ} {L u : ℝ}
    (hL : 0 < L) (hm : 0 < m) :
    Real.exp
        (-(((leftPowerScale L m n)⁻¹ * u) ^ (2 * m) * (L / 2) ^ (2 * n)) / 2) =
      leftTransformedMajorant m n u := by
  unfold leftTransformedMajorant
  congr 1
  have hscale := leftPowerScale_pow (m := m) (n := n) hL hm
  have hLne : L ^ (2 * n) ≠ 0 := pow_ne_zero _ (ne_of_gt hL)
  rw [mul_pow, inv_pow, hscale, div_pow]
  field_simp

/-- On the positive ray the transformed profile is exactly the standard
`rpow` exponential profile used by Mathlib's integrability theorem. -/
private theorem leftTransformedMajorant_eq_rpow_on_Ioi {m n : ℕ} {u : ℝ}
    (_hu : u ∈ Ioi (0 : ℝ)) :
    leftTransformedMajorant m n u =
      Real.exp (-((2 : ℝ) ^ (2 * n))⁻¹ / 2 * u ^ (2 * m : ℝ)) := by
  unfold leftTransformedMajorant
  rw [← Real.rpow_natCast]
  push_cast
  congr 1
  field_simp

/-- The transformed profile is integrable on the positive ray. -/
theorem integrableOn_leftTransformedMajorant_Ioi {m n : ℕ} (hm : 0 < m) :
    IntegrableOn (leftTransformedMajorant m n) (Ioi 0) := by
  have hp : (1 : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hb : 0 < ((2 : ℝ) ^ (2 * n))⁻¹ / 2 := by positivity
  have hstandard := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (2 * m : ℝ))
    (s := (0 : ℝ)) (by norm_num) hp hb
  refine hstandard.congr_fun (fun u hu => ?_) measurableSet_Ioi
  rw [leftTransformedMajorant_eq_rpow_on_Ioi hu]
  simp only [Real.rpow_zero, one_mul]
  congr 1
  ring

#print axioms left_majorant_scaled_eq_transformed
#print axioms integrableOn_leftTransformedMajorant_Ioi

end

end VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924
