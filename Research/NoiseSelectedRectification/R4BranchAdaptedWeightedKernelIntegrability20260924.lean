import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedRightHalflineWeightedMajorantAtom20260924

/-!
# Lebesgue integrability of the literal weighted R4 kernel

The two midpoint carriers are `Iic (L / 2)` and `Ioi (L / 2)`.  They are
disjoint and exhaustive, so the midpoint is assigned to the left branch
exactly once.
-/

namespace VPSP.R4BranchAdaptedWeightedKernelIntegrability20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924
open VPSP.R4BranchAdaptedRightHalflineWeightedMajorantAtom20260924

/-- The even-power weighted exponential profile used for each frozen-contact
halfline majorant. -/
private def weightedEvenProfile (k : ℕ) (b α x : ℝ) : ℝ :=
  |x| ^ α * Real.exp (-b * x ^ (2 * k))

private theorem integrable_weightedEvenProfile {k : ℕ} {b α : ℝ}
    (hk : 0 < k) (hb : 0 < b) (hα : 0 ≤ α) :
    Integrable (weightedEvenProfile k b α) volume := by
  have hp : (1 : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * k by omega)
  have hα' : -1 < α := by linarith
  have hpos := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (2 * k : ℝ)) (s := α) (b := b) hα' hp hb
  have hpos' : Integrable (weightedEvenProfile k b α)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [show weightedEvenProfile k b α x =
        |x| ^ α * Real.exp (-b * x ^ (2 * k)) by rfl, abs_of_pos hx,
      ← Real.rpow_natCast (x := x) (n := 2 * k)]
    push_cast
    rfl
  have hneg :=
    (MeasurePreserving.integrableOn_comp_preimage
      (Measure.measurePreserving_neg volume) (Homeomorph.neg ℝ).measurableEmbedding).2 hpos'
  rw [show (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext; simp] at hneg
  have hneg' : Integrable (weightedEvenProfile k b α)
      (volume.restrict (Iio (0 : ℝ))) := by
    change IntegrableOn (weightedEvenProfile k b α) (Iio 0) volume
    convert hneg using 1
    funext x
    have heven : Even (2 * k) := ⟨k, by omega⟩
    simp [weightedEvenProfile, heven.neg_pow]
  have hcont : Continuous (weightedEvenProfile k b α) := by
    unfold weightedEvenProfile
    apply Continuous.mul
    · apply Continuous.rpow_const
      · fun_prop
      · intro x
        exact Or.inr hα
    · fun_prop
  have hzero : Integrable (weightedEvenProfile k b α)
      (volume.restrict (Icc (0 : ℝ) 0)) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hright : Integrable (weightedEvenProfile k b α)
      (volume.restrict (Ici (0 : ℝ))) := by
    have hcover : Icc (0 : ℝ) 0 ∪ Ioi 0 = Ici 0 := by
      ext x
      simp
    rw [← hcover]
    exact IntegrableOn.union hzero hpos'
  rw [← integrableOn_univ]
  have hcover : Iio (0 : ℝ) ∪ Ici 0 = Set.univ := by
    ext x
    simp
  rw [← hcover]
  exact IntegrableOn.union hneg' hright

private theorem integrableOn_left_weighted_majorant {m n : ℕ} {α L : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hα : 0 ≤ α) :
    Integrable (fun y : ℝ => |y| ^ α *
      Real.exp (-(y ^ (2 * m) * (L / 2) ^ (2 * n)) / 2)) volume := by
  have hb : 0 < (L / 2) ^ (2 * n) / 2 := by positivity
  have hprofile := integrable_weightedEvenProfile (k := m)
    (b := (L / 2) ^ (2 * n) / 2) (α := α)
    hm hb hα
  convert hprofile using 1
  funext y
  congr 2
  ring

private theorem integrableOn_right_weighted_majorant {m n : ℕ} {α L : ℝ}
    (hL : 0 < L) (hn : 0 < n) (hα : 0 ≤ α) :
    Integrable (fun y : ℝ => |y - L| ^ α *
      Real.exp (-((y - L) ^ (2 * n) * (L / 2) ^ (2 * m)) / 2)) volume := by
  have hb : 0 < (L / 2) ^ (2 * m) / 2 := by positivity
  have hprofile := integrable_weightedEvenProfile (k := n)
    (b := (L / 2) ^ (2 * m) / 2) (α := α)
    hn hb hα
  have htranslate := hprofile.comp_add_right (-L)
  convert htranslate using 1
  funext y
  simp only [weightedEvenProfile]
  congr 2
  ring

/-- With positive contact orders and a nonnegative nearest-contact exponent,
the literal two-contact weighted kernel is Lebesgue integrable. -/
theorem integrable_twoContactDistance_rpow_mul_h {m n : ℕ} {α L : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α) :
    Integrable (fun y : ℝ => twoContactDistance L y ^ α * h m n L y) volume := by
  let f : ℝ → ℝ := fun y => twoContactDistance L y ^ α * h m n L y
  have hleftMajor := integrableOn_left_weighted_majorant (m := m) (n := n)
    (α := α) hL hm hα
  have hrightMajor := integrableOn_right_weighted_majorant (m := m) (n := n)
    (α := α) hL hn hα
  have hleft : Integrable f (volume.restrict (Iic (L / 2))) := by
    apply Integrable.mono' hleftMajor.integrableOn
    · unfold f twoContactDistance h
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact nearestContact_rpow_mul_h_le_leftWeightedMajorant hL hy
      · exact mul_nonneg
          (Real.rpow_nonneg (by
            unfold twoContactDistance
            exact le_min (abs_nonneg _) (abs_nonneg _)) α)
          (h_nonneg m n L y)
  have hrightClosed : Integrable f (volume.restrict (Ici (L / 2))) := by
    apply Integrable.mono' hrightMajor.integrableOn
    · unfold f twoContactDistance h
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact weighted_h_le_right_halfline_majorant hL hy
      · exact mul_nonneg
          (Real.rpow_nonneg (by
            unfold twoContactDistance
            exact le_min (abs_nonneg _) (abs_nonneg _)) α)
          (h_nonneg m n L y)
  have hright : Integrable f (volume.restrict (Ioi (L / 2))) :=
    IntegrableOn.mono_set hrightClosed Ioi_subset_Ici_self
  apply integrableOn_univ.mp
  have hcover : Iic (L / 2) ∪ Ioi (L / 2) = Set.univ := by
    ext y
    simp
  rw [← hcover]
  exact IntegrableOn.union hleft hright

#print axioms integrable_twoContactDistance_rpow_mul_h

end

end VPSP.R4BranchAdaptedWeightedKernelIntegrability20260924
