/-
  MathlibBridgesLaplaceTools.lean
  ────────────────────────────────────────────────────────────────────────
  Additive bridge: re-exports a small, NSR-friendly subset of Mathlib's
  Gaussian-integrability infrastructure with names matching R7 / R4 / G*
  atomic usage in this research tree.

  Reference blueprint:
    Research/NoiseSelectedRectification/todo/R7_MATHLIB_TAUBERIAN_AUDIT_20260917.md
    §6 Recommendations, bullet 1.

  Strict non-claim. Additive only. Does NOT establish any of:
    - Wiener–Ikehara / Hardy–Littlewood / Karamata Tauberian theorem
    - Selberg–Delange method
    - Post–Widder real-variable Tauberian
    - Analytic saddle-point / steepest-descent lemma
    - Any claim that Mathlib 520045ab (Lean 4.32.1 pin) contains theorems
      it does not in fact contain.

  Signatures here match Mathlib's underlying lemma shape so that the
  proof is the identity (with `b := 1` or `b := 1/2`). The "wrapper"
  value is in the discoverable name + the explicit `R7` / `G*` usage
  comments. Downstream code that prefers `-x^2` syntactic form can
  rewrite via `simp [mul_one, neg_mul]` at the call site.

  Promotion rules (per ASSUMPTION_TRUST_AUDIT.md):
    1. Trusted-boundary whitelist (`scripts/NSRTrustedBoundary.lean`)
       must import this module.
    2. `bash scripts/check_nsr_trusted_boundary.sh` must exit 0.
    3. Closure may only contain `propext`, `Classical.choice`, `Quot.sound`.
    4. No downstream theorem may cite any wrapper here as evidence of a
       Tauberian conclusion — the wrappers carry no such content.
-/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set

namespace VPSP.MathlibBridgesLaplaceTools

/-! ## §1. Gaussian integrability wrappers for `b = 1` (audit §1.2) -/

/-- Integrability of `x^k * exp (-1 * x^2)` on `Ioi 0` for any natural `k`
    (interpreted as `x ^ (k : ℝ)`).

    Used as the head integrability step in R7 scalar `t^k * exp (-c t)`
    atoms (cf. R7Scalar*NatAsymptotic series). -/
theorem integrableOn_Ioi_nat_pow_mul_exp_neg_sq (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ (k : ℝ) * Real.exp (-1 * x ^ 2)) (Set.Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (lt_of_lt_of_le (show (-1 : ℝ) < 0 by norm_num) (Nat.cast_nonneg k))

/-- Integrability of `x^s * exp (-1 * x^2)` on `Ioi 0` for any real `s > -1`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_sq {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-1 * x ^ 2)) (Set.Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos hs

/-- `exp (-1 * x^2)` is integrable on the whole real line. -/
theorem integrable_exp_neg_sq :
    Integrable fun x : ℝ => Real.exp (-1 * x ^ 2) :=
  integrable_exp_neg_mul_sq (b := 1) one_pos

/-- `x^s * exp (-1 * x^2)` is integrable on the whole real line for `s > -1`. -/
theorem integrable_rpow_mul_exp_neg_sq {s : ℝ} (hs : -1 < s) :
    Integrable fun x : ℝ => x ^ s * Real.exp (-1 * x ^ 2) :=
  integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos hs

/-! ## §2. Gaussian integrability wrappers for `b = 1/2` (audit §1.2, §2.7) -/

/-- `exp (-(1/2) * x^2)` is integrable on the whole real line
    (R7 equation-(49) full-ray integrability, audit §2.7). -/
theorem integrable_exp_neg_half_mul_sq :
    Integrable fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2) :=
  integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)

/-- `exp (-(1/2) * x^2)` is integrable on `Ioi 0`
    (R7 equation-(49) head-side integrability, audit §2.7). -/
theorem integrableOn_Ioi_exp_neg_half_mul_sq :
    IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) (Set.Ioi 0) :=
  integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)

/-- `x^s * exp (-(1/2) * x^2)` integrable on `Ioi 0` for any real `s > -1`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_half_mul_sq {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-(1 / 2) * x ^ 2)) (Set.Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) hs

/-! ## §3. Asymptotic dominance wrappers (audit §1.2) -/

/-- `exp (-b x²) =o[Filter.atTop] (exp (-x))` for any `b > 0`. -/
theorem exp_neg_mul_sq_isLittleO_exp_neg_default {b : ℝ} (hb : 0 < b) :
    (fun x : ℝ => Real.exp (-b * x ^ 2)) =o[Filter.atTop] fun x : ℝ => Real.exp (-x) :=
  exp_neg_mul_sq_isLittleO_exp_neg hb

/-- `x^s * exp (-b x²) =o[Filter.atTop] (exp (-(1/2) * x))` for any `b > 0`, any real `s`.

    Note: Mathlib's lemma concludes against `exp (-(1/2) * x)`, the
    Riemann–Lebesgue-scale decay rate for `|x|^s exp(-b x^2)` with `b > 0`. -/
theorem rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg_default
    {b : ℝ} (hb : 0 < b) (s : ℝ) :
    (fun x : ℝ => x ^ s * Real.exp (-b * x ^ 2)) =o[Filter.atTop] fun x : ℝ => Real.exp (-(1 / 2) * x) :=
  rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb s

end VPSP.MathlibBridgesLaplaceTools
