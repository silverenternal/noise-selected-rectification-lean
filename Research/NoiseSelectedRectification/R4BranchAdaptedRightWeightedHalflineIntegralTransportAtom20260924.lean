import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedRightHalflineIntegralAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedRightHalflineWeightedMajorantAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedRightWeightedTransformedProfileIntegrabilityAtom20260924

/-!
# Weighted integral transport on the R4 right halfline

This atom transports the weighted right-halfline estimate through the literal
translation by the right contact and the order-sensitive positive dilation.
The lower endpoint remains `s * (L / 2 - L)`, and the result retains both the
Jacobian `s⁻¹` and the weight factor `(s⁻¹)^α`.
-/

namespace VPSP.R4BranchAdaptedRightWeightedHalflineIntegralTransportAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedRightHalflineIntegralAtom20260924
open VPSP.R4BranchAdaptedRightHalflineWeightedMajorantAtom20260924
open VPSP.R4BranchAdaptedRightWeightedTransformedProfileIntegrabilityAtom20260924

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

private theorem integral_Ici_comp_add_right {f : ℝ → ℝ} (a d : ℝ) :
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

private theorem integral_Ici_comp_inv_mul {f : ℝ → ℝ} {s a : ℝ} (hs : 0 < s) :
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

/-- The fixed weighted right profile is integrable on every right halfline
whose endpoint is nonpositive. -/
theorem integrableOn_rightWeightedTransformedProfile_Ici {m n : ℕ} {α a : ℝ}
    (hn : 0 < n) (hα : 0 ≤ α) (ha : a ≤ 0) :
    Integrable (rightWeightedTransformedProfile m n α) (volume.restrict (Ici a)) := by
  have hp := integrableOn_rightWeightedTransformedProfile_Ioi (m := m) (n := n) hn hα
  have hcont : Continuous (rightWeightedTransformedProfile m n α) := by
    unfold rightWeightedTransformedProfile
    apply Continuous.mul
    · apply Continuous.rpow_const
      · fun_prop
      · intro u
        exact Or.inr hα
    · fun_prop
  have hcompact : Integrable (rightWeightedTransformedProfile m n α)
      (volume.restrict (Icc a 0)) := by
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have heq : Icc a 0 ∪ Ioi (0 : ℝ) = Ici a := by
    ext u
    simp only [mem_union, mem_Icc, mem_Ioi, mem_Ici]
    constructor
    · rintro (⟨hu, _⟩ | hu)
      · exact hu
      · exact ha.trans hu.le
    · intro hu
      by_cases h : 0 < u
      · exact Or.inr h
      · exact Or.inl ⟨hu, le_of_not_gt h⟩
  rw [← heq]
  exact IntegrableOn.union hcompact hp

private theorem right_weighted_scaled_le_profile {m n : ℕ} {α L u : ℝ}
    (hL : 0 < L) (hn : 0 < n)
    (hu : u ∈ Ici (rightPowerScale L m n * (L / 2 - L))) :
    rightPowerScale L m n ^ α *
        (twoContactDistance L (L + (rightPowerScale L m n)⁻¹ * u) ^ α *
          h m n L (L + (rightPowerScale L m n)⁻¹ * u)) ≤
      rightWeightedTransformedProfile m n α u := by
  let s := rightPowerScale L m n
  have hs : 0 < s := rightPowerScale_pos hL
  have hy : L / 2 ≤ L + s⁻¹ * u := by
    have hu' : s * (L / 2 - L) ≤ u := hu
    have hdisp : L / 2 - L ≤ s⁻¹ * u := (le_inv_mul_iff₀ hs).mpr hu'
    linarith
  have hmajorant := weighted_h_le_right_halfline_majorant (m := m) (n := n)
    (α := α) hL hy
  have hweight : s ^ α * |(L + s⁻¹ * u) - L| ^ α = |u| ^ α := by
    rw [show (L + s⁻¹ * u) - L = s⁻¹ * u by ring, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hs.le),
      Real.mul_rpow (inv_nonneg.mpr hs.le) (abs_nonneg u), ← mul_assoc,
      ← Real.mul_rpow hs.le (inv_nonneg.mpr hs.le), mul_inv_cancel₀ (ne_of_gt hs),
      Real.one_rpow, one_mul]
  have hprofile :
      Real.exp (-(((L + s⁻¹ * u) - L) ^ (2 * n) * (L / 2) ^ (2 * m)) / 2) =
        Real.exp (-(u ^ (2 * n) / (2 : ℝ) ^ (2 * m)) / 2) := by
    congr 1
    rw [show (L + s⁻¹ * u) - L = s⁻¹ * u by ring, mul_pow, inv_pow,
      rightPowerScale_pow (m := m) (n := n) hL hn, div_pow]
    have hLne : L ^ (2 * m) ≠ 0 := pow_ne_zero _ (ne_of_gt hL)
    field_simp
  unfold rightWeightedTransformedProfile
  calc
    s ^ α * (twoContactDistance L (L + s⁻¹ * u) ^ α *
        h m n L (L + s⁻¹ * u)) ≤
        s ^ α * (|(L + s⁻¹ * u) - L| ^ α *
          Real.exp (-(((L + s⁻¹ * u) - L) ^ (2 * n) * (L / 2) ^ (2 * m)) / 2)) := by
      exact mul_le_mul_of_nonneg_left hmajorant (Real.rpow_nonneg hs.le α)
    _ = |u| ^ α *
        Real.exp (-(((L + s⁻¹ * u) - L) ^ (2 * n) * (L / 2) ^ (2 * m)) / 2) := by
      rw [← mul_assoc, hweight]
    _ = _ := by rw [hprofile]

/-- The weighted right-halfline kernel integral is controlled by the exact
translation-and-dilation transport of the fixed right profile. -/
theorem integral_Ici_nearestContact_rpow_mul_h_le_rightWeightedTransformedProfile
    {m n : ℕ} {α L : ℝ} (hL : 0 < L) (hn : 0 < n) (hα : 0 ≤ α) :
    (∫ y in Ici (L / 2), twoContactDistance L y ^ α * h m n L y) ≤
      (rightPowerScale L m n)⁻¹ * (rightPowerScale L m n)⁻¹ ^ α *
        ∫ u in Ici (rightPowerScale L m n * (L / 2 - L)),
          rightWeightedTransformedProfile m n α u := by
  let s := rightPowerScale L m n
  have hs : 0 < s := by
    dsimp [s]
    exact rightPowerScale_pos hL
  have hendpoint : s * (L / 2 - L) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hs.le
    linarith
  have hprofile : Integrable (rightWeightedTransformedProfile m n α)
      (volume.restrict (Ici (s * (L / 2 - L)))) :=
    integrableOn_rightWeightedTransformedProfile_Ici hn hα hendpoint
  have hscaled : Integrable
      (fun u : ℝ => s ^ α *
        (twoContactDistance L (L + s⁻¹ * u) ^ α * h m n L (L + s⁻¹ * u)))
      (volume.restrict (Ici (s * (L / 2 - L)))) := by
    apply Integrable.mono' hprofile
    · unfold twoContactDistance h
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · simpa only [s] using right_weighted_scaled_le_profile
          (m := m) (n := n) (α := α) hL hn hu
      · exact mul_nonneg (Real.rpow_nonneg hs.le α)
          (mul_nonneg (Real.rpow_nonneg (by
            unfold twoContactDistance
            exact le_min (abs_nonneg _) (abs_nonneg _)) α)
            (h_nonneg m n L (L + s⁻¹ * u)))
  have hmono :
      (∫ u in Ici (s * (L / 2 - L)), s ^ α *
        (twoContactDistance L (L + s⁻¹ * u) ^ α * h m n L (L + s⁻¹ * u))) ≤
      ∫ u in Ici (s * (L / 2 - L)), rightWeightedTransformedProfile m n α u := by
    apply integral_mono_ae hscaled hprofile
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    simpa only [s] using right_weighted_scaled_le_profile
      (m := m) (n := n) (α := α) hL hn hu
  have hscaledIntegral :
      s ^ α * ∫ u in Ici (s * (L / 2 - L)),
        twoContactDistance L (L + s⁻¹ * u) ^ α * h m n L (L + s⁻¹ * u) ≤
      ∫ u in Ici (s * (L / 2 - L)), rightWeightedTransformedProfile m n α u := by
    rw [← integral_const_mul]
    exact hmono
  have hfactor :
      ∫ u in Ici (s * (L / 2 - L)),
        twoContactDistance L (L + s⁻¹ * u) ^ α * h m n L (L + s⁻¹ * u) ≤
      s⁻¹ ^ α * ∫ u in Ici (s * (L / 2 - L)),
        rightWeightedTransformedProfile m n α u := by
    calc
      _ = (s ^ α)⁻¹ *
          (s ^ α * ∫ u in Ici (s * (L / 2 - L)),
            twoContactDistance L (L + s⁻¹ * u) ^ α * h m n L (L + s⁻¹ * u)) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hs α)]
      _ ≤ (s ^ α)⁻¹ * ∫ u in Ici (s * (L / 2 - L)),
          rightWeightedTransformedProfile m n α u := by
        exact mul_le_mul_of_nonneg_left hscaledIntegral
          (inv_nonneg.mpr (Real.rpow_nonneg hs.le α))
      _ = _ := by rw [← Real.inv_rpow hs.le]
  rw [integral_Ici_comp_add_right (a := L / 2) (d := L)]
  rw [integral_Ici_comp_inv_mul hs]
  have hfinal := mul_le_mul_of_nonneg_left hfactor (inv_nonneg.mpr hs.le)
  simpa only [s, mul_assoc, add_comm] using hfinal

#print axioms integrableOn_rightWeightedTransformedProfile_Ici
#print axioms integral_Ici_nearestContact_rpow_mul_h_le_rightWeightedTransformedProfile

end

end VPSP.R4BranchAdaptedRightWeightedHalflineIntegralTransportAtom20260924
