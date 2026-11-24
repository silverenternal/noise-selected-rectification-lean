import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelIntegrability20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedRightHalflineMajorantAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftTransformedMajorantAtom20260924

/-!
# R4 branch-adapted right-halfline integral atom

The literal kernel on the actual right midpoint halfline is bounded by its
right-contact majorant.  This module records the restricted integral bound
with the two contact orders and the factor `1 / 2` left visible.  It does not
combine this term with the left halfline or assert display (13).
-/

namespace VPSP.R4BranchAdaptedRightHalflineIntegralAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedAlgebraicKernelIntegrability20260924
open VPSP.R4BranchAdaptedRightHalflineMajorantAtom20260924
open VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924
open VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924

/-- The explicit right-halfline majorant.  The displacement from the right
contact has order `n`, while the frozen left contact has order `m`. -/
def rightHalflineMajorant (m n : ℕ) (L y : ℝ) : ℝ :=
  Real.exp (-((y - L) ^ (2 * n) * (L / 2) ^ (2 * m)) / 2)

private theorem add_mem_Ici_iff {a d t : ℝ} :
    t + d ∈ Ici a ↔ t ∈ Ici (a - d) := by
  rw [mem_Ici, mem_Ici]
  constructor <;> intro h <;> linarith

private theorem indicator_comp_add_right_eq_indicator {f : ℝ → ℝ} {a d : ℝ} :
    (fun t : ℝ => (Ici a).indicator f (t + d)) =
      (Ici (a - d)).indicator (fun t : ℝ => f (t + d)) := by
  funext t
  by_cases ht : t ∈ Ici (a - d)
  · have htd : t + d ∈ Ici a := add_mem_Ici_iff.mpr ht
    simp [ht, htd]
  · have htd : t + d ∉ Ici a := fun h => ht (add_mem_Ici_iff.mp h)
    simp [ht, htd]

/-- Exact translation transport of a right halfline for Lebesgue integral. -/
theorem integral_Ici_comp_add_right {f : ℝ → ℝ} (a d : ℝ) :
    (∫ y in Ici a, f y) = ∫ t in Ici (a - d), f (t + d) := by
  let g : ℝ → ℝ := (Ici a).indicator f
  have htranslate : (∫ t : ℝ, g (t + d)) = ∫ t : ℝ, g t :=
    integral_add_right_eq_self g d
  have hrewritten : (∫ t : ℝ, g (t + d)) =
      ∫ t in Ici (a - d), f (t + d) := by
    rw [indicator_comp_add_right_eq_indicator]
    rw [integral_indicator measurableSet_Ici]
  rw [hrewritten] at htranslate
  rw [← integral_indicator measurableSet_Ici]
  change (∫ y : ℝ, g y) = _
  exact htranslate.symm

private theorem inv_mul_mem_Ici_iff {s a u : ℝ} (hs : 0 < s) :
    s⁻¹ * u ∈ Ici a ↔ u ∈ Ici (s * a) := by
  rw [mem_Ici, mem_Ici]
  exact le_inv_mul_iff₀ hs

private theorem indicator_comp_inv_mul_eq_indicator_Ici {f : ℝ → ℝ} {s a : ℝ}
    (hs : 0 < s) :
    (fun u : ℝ => (Ici a).indicator f (s⁻¹ * u)) =
      (Ici (s * a)).indicator (fun u : ℝ => f (s⁻¹ * u)) := by
  funext u
  by_cases hu : u ∈ Ici (s * a)
  · have hsu : s⁻¹ * u ∈ Ici a := (inv_mul_mem_Ici_iff hs).mpr hu
    simp [hu, hsu]
  · have hsu : s⁻¹ * u ∉ Ici a := fun h => hu ((inv_mul_mem_Ici_iff hs).mp h)
    simp [hu, hsu]

/-- Exact positive-dilation transport of a right halfline for Lebesgue
integral, including the Jacobian `s⁻¹`. -/
theorem integral_Ici_comp_inv_mul {f : ℝ → ℝ} {s a : ℝ} (hs : 0 < s) :
    (∫ y in Ici a, f y) = s⁻¹ * ∫ u in Ici (s * a), f (s⁻¹ * u) := by
  let g : ℝ → ℝ := (Ici a).indicator f
  have hcov := Measure.integral_comp_mul_left g s⁻¹
  have hsinv : |(s⁻¹)⁻¹| = s := by
    rw [inv_inv, abs_of_pos hs]
  rw [hsinv, smul_eq_mul] at hcov
  have hrewritten : (∫ u : ℝ, g (s⁻¹ * u)) =
      ∫ u in Ici (s * a), f (s⁻¹ * u) := by
    rw [indicator_comp_inv_mul_eq_indicator_Ici hs]
    rw [integral_indicator measurableSet_Ici]
  rw [hrewritten] at hcov
  rw [← integral_indicator measurableSet_Ici]
  change (∫ y : ℝ, g y) = _
  calc
    (∫ y : ℝ, g y) = s⁻¹ * (s * ∫ y : ℝ, g y) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
    _ = s⁻¹ * ∫ u in Ici (s * a), f (s⁻¹ * u) := by rw [← hcov]

/-- The right-contact scale is the left scale with the contact orders
exchanged. -/
def rightPowerScale (L : ℝ) (m n : ℕ) : ℝ := leftPowerScale L n m

theorem rightPowerScale_pos {L : ℝ} {m n : ℕ} (hL : 0 < L) :
    0 < rightPowerScale L m n :=
  leftPowerScale_pos hL

theorem rightPowerScale_pow {L : ℝ} {m n : ℕ} (hL : 0 < L) (hn : 0 < n) :
    rightPowerScale L m n ^ (2 * n) = L ^ (2 * m) :=
  leftPowerScale_pow (m := n) (n := m) hL hn

private theorem integrable_rightTransformedMajorant (m n : ℕ) (hn : 0 < n) :
    Integrable (leftTransformedMajorant n m) := by
  have hpos : IntegrableOn (leftTransformedMajorant n m) (Ioi 0) :=
    integrableOn_leftTransformedMajorant_Ioi hn
  have hneg_open : IntegrableOn (fun u : ℝ => leftTransformedMajorant n m (-u))
      (Iio 0) := by
    simpa using hpos.comp_neg
  have hneg : IntegrableOn (fun u : ℝ => leftTransformedMajorant n m (-u))
      (Iic 0) :=
    (integrableOn_Iic_iff_integrableOn_Iio).mpr hneg_open
  have heven : Even (2 * n) := ⟨n, by omega⟩
  have hneg' : IntegrableOn (leftTransformedMajorant n m) (Iic 0) := by
    convert hneg using 1
    funext u
    unfold leftTransformedMajorant
    rw [heven.neg_pow]
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact (integrableOn_union).mpr ⟨hneg', hpos⟩

private theorem rightHalflineMajorant_eq_transformed_comp {m n : ℕ} {L y : ℝ}
    (hL : 0 < L) (hn : 0 < n) :
    rightHalflineMajorant m n L y =
      leftTransformedMajorant n m (rightPowerScale L m n * (y - L)) := by
  unfold rightHalflineMajorant leftTransformedMajorant
  congr 1
  have hscale := rightPowerScale_pow (m := m) (n := n) hL hn
  have hLne : L ^ (2 * m) ≠ 0 := pow_ne_zero _ (ne_of_gt hL)
  rw [mul_pow, hscale, div_pow]
  field_simp

private theorem integrable_rightHalflineMajorant {m n : ℕ} {L : ℝ}
    (hL : 0 < L) (hn : 0 < n) :
    Integrable (rightHalflineMajorant m n L) := by
  let q : ℝ → ℝ := leftTransformedMajorant n m
  have hq : Integrable q := integrable_rightTransformedMajorant m n hn
  have hqscale : Integrable (fun y : ℝ => q (rightPowerScale L m n * y)) :=
    hq.comp_mul_left' (ne_of_gt (rightPowerScale_pos hL))
  have hqaffine : Integrable (fun y : ℝ => q (rightPowerScale L m n * (y - L))) := by
    convert hqscale.comp_add_right (-L) using 1
    ext y
    simp [sub_eq_add_neg]
  have heq : rightHalflineMajorant m n L =
      fun y : ℝ => q (rightPowerScale L m n * (y - L)) := by
    funext y
    exact rightHalflineMajorant_eq_transformed_comp hL hn
  rw [heq]
  exact hqaffine

/-- The actual restricted kernel integral is bounded by the actual
right-halfline majorant integral. -/
theorem integralOn_h_le_integralOn_rightHalflineMajorant {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {L : ℝ} (hL : 0 < L) :
    (∫ y : ℝ in Ici (L / 2), h m n L y) ≤
      ∫ y : ℝ in Ici (L / 2), rightHalflineMajorant m n L y := by
  apply setIntegral_mono_on (integrable_h hm hn L).integrableOn
    (integrable_rightHalflineMajorant hL hn).integrableOn measurableSet_Ici
  intro y hy
  exact h_le_right_halfline_majorant hL hy

/-- The right majorant has an exact translation-and-dilation transport at
the order-sensitive scale.  Its lower endpoint is retained as
`- rightPowerScale * (L / 2)`. -/
theorem integralOn_rightHalflineMajorant_transport {m n : ℕ} {L : ℝ}
    (hL : 0 < L) :
    (∫ y in Ici (L / 2), rightHalflineMajorant m n L y) =
      (rightPowerScale L m n)⁻¹ *
        ∫ u in Ici (rightPowerScale L m n * (L / 2 - L)),
          rightHalflineMajorant m n L (L + (rightPowerScale L m n)⁻¹ * u) := by
  let s := rightPowerScale L m n
  calc
    (∫ y in Ici (L / 2), rightHalflineMajorant m n L y) =
        ∫ t in Ici (L / 2 - L), rightHalflineMajorant m n L (t + L) :=
      integral_Ici_comp_add_right (a := L / 2) (d := L)
    _ = s⁻¹ * ∫ u in Ici (s * (L / 2 - L)),
          rightHalflineMajorant m n L (s⁻¹ * u + L) :=
      integral_Ici_comp_inv_mul (f := fun t : ℝ => rightHalflineMajorant m n L (t + L))
        (rightPowerScale_pos hL)
    _ = (rightPowerScale L m n)⁻¹ *
        ∫ u in Ici (rightPowerScale L m n * (L / 2 - L)),
          rightHalflineMajorant m n L (L + (rightPowerScale L m n)⁻¹ * u) := by
      dsimp [s]
      congr 2
      funext u
      congr 1
      ring

/-- The actual right-halfline kernel integral is bounded by the transported
right majorant, with its literal endpoint and Jacobian visible. -/
theorem integralOn_h_le_rightHalflineMajorant_transport {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {L : ℝ} (hL : 0 < L) :
    (∫ y in Ici (L / 2), h m n L y) ≤
      (rightPowerScale L m n)⁻¹ *
        ∫ u in Ici (rightPowerScale L m n * (L / 2 - L)),
          rightHalflineMajorant m n L (L + (rightPowerScale L m n)⁻¹ * u) := by
  rw [← integralOn_rightHalflineMajorant_transport hL]
  exact integralOn_h_le_integralOn_rightHalflineMajorant hm hn hL

#print axioms rightPowerScale_pos
#print axioms rightPowerScale_pow
#print axioms integral_Ici_comp_add_right
#print axioms integral_Ici_comp_inv_mul
#print axioms integralOn_h_le_integralOn_rightHalflineMajorant
#print axioms integralOn_rightHalflineMajorant_transport
#print axioms integralOn_h_le_rightHalflineMajorant_transport

end
end VPSP.R4BranchAdaptedRightHalflineIntegralAtom20260924
