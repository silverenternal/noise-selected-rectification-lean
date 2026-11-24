import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftWeightedTransformedProfileIntegrabilityAtom20260924

/-!
# Weighted integral transport on the R4 left halfline

This atom turns the registered weighted pointwise left-halfline scaling
estimate into a restricted Lebesgue-integral inequality.  It retains the
literal `Iic` carrier and both factors arising from the dilation: the
Jacobian `s⁻¹` and the weight factor `(s⁻¹)^α`.  It does not combine the two
contact branches, estimate the fixed-profile integral, or assert display
(13).
-/

namespace VPSP.R4BranchAdaptedLeftWeightedHalflineIntegralTransportAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924
open VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924
open VPSP.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924
open VPSP.R4BranchAdaptedLeftWeightedTransformedProfileIntegrabilityAtom20260924

/-- The fixed weighted left profile is integrable on any left halfline whose
endpoint is nonnegative.  The positive ray is reflected to the negative ray,
and the remaining compact interval is handled by continuity. -/
theorem integrableOn_leftWeightedTransformedProfile_Iic {m n : ℕ} {α a : ℝ}
    (hm : 0 < m) (hα : 0 ≤ α) (ha : 0 ≤ a) :
    Integrable (leftWeightedTransformedProfile m n α) (volume.restrict (Iic a)) := by
  have hp := integrableOn_leftWeightedTransformedProfile_Ioi (m := m) (n := n) hm hα
  have hneg :=
    (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding).2 hp
  rw [show (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext; simp] at hneg
  have hneg' : Integrable (leftWeightedTransformedProfile m n α) (volume.restrict (Iio 0)) := by
    change IntegrableOn (leftWeightedTransformedProfile m n α) (Iio 0) volume
    convert hneg using 1
    funext u
    simp [leftWeightedTransformedProfile, leftTransformedMajorant]
  have hcont : Continuous (leftWeightedTransformedProfile m n α) := by
    unfold leftWeightedTransformedProfile leftTransformedMajorant
    apply Continuous.mul
    · apply Continuous.rpow_const
      · fun_prop
      · intro u
        exact Or.inr hα
    · fun_prop
  have hcompact : Integrable (leftWeightedTransformedProfile m n α)
      (volume.restrict (Icc 0 a)) := by
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have heq : Iio (0 : ℝ) ∪ Icc 0 a = Iic a := by
    ext u
    simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
    constructor
    · rintro (hu | ⟨_, hu⟩)
      · exact hu.le.trans ha
      · exact hu
    · intro hu
      by_cases h : u < 0
      · exact Or.inl h
      · exact Or.inr ⟨le_of_not_gt h, hu⟩
  rw [← heq]
  exact IntegrableOn.union hneg' hcompact

/-- The weighted left-halfline kernel integral is controlled by the exact
transport of the fixed weighted profile.  The right-hand side uses the same
Lebesgue measure restricted to the literal image halfline. -/
theorem integral_Iic_nearestContact_rpow_mul_h_le_leftWeightedTransformedProfile
    {m n : ℕ} {α L : ℝ} (hL : 0 < L) (hm : 0 < m) (hα : 0 ≤ α) :
    (∫ y in Iic (L / 2), twoContactDistance L y ^ α * h m n L y) ≤
      (leftPowerScale L m n)⁻¹ * (leftPowerScale L m n)⁻¹ ^ α *
        ∫ u in Iic (leftPowerScale L m n * (L / 2)),
          leftWeightedTransformedProfile m n α u := by
  let s := leftPowerScale L m n
  have hs : 0 < s := by
    dsimp [s]
    exact leftPowerScale_pos hL
  have hendpoint : 0 ≤ s * (L / 2) := by positivity
  have hprofile : Integrable (leftWeightedTransformedProfile m n α)
      (volume.restrict (Iic (s * (L / 2)))) :=
    integrableOn_leftWeightedTransformedProfile_Iic hm hα hendpoint
  have hscaled : Integrable
      (fun u : ℝ => s ^ α *
        (twoContactDistance L (s⁻¹ * u) ^ α * h m n L (s⁻¹ * u)))
      (volume.restrict (Iic (s * (L / 2)))) := by
    apply Integrable.mono' hprofile
    · unfold twoContactDistance h
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · simpa only [s] using
          scaled_nearestContact_rpow_mul_h_le_leftWeightedTransformedProfile
            (m := m) (n := n) (α := α) hL hm hu
      · exact mul_nonneg (Real.rpow_nonneg hs.le α)
          (mul_nonneg (Real.rpow_nonneg (by
            unfold twoContactDistance
            exact le_min (abs_nonneg _) (abs_nonneg _)) α)
            (h_nonneg m n L (s⁻¹ * u)))
  have hmono :
      (∫ u in Iic (s * (L / 2)), s ^ α *
        (twoContactDistance L (s⁻¹ * u) ^ α * h m n L (s⁻¹ * u))) ≤
      ∫ u in Iic (s * (L / 2)), leftWeightedTransformedProfile m n α u := by
    apply integral_mono_ae hscaled hprofile
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    simpa only [s] using
      scaled_nearestContact_rpow_mul_h_le_leftWeightedTransformedProfile
        (m := m) (n := n) (α := α) hL hm hu
  have hscaledIntegral :
      s ^ α * ∫ u in Iic (s * (L / 2)),
        twoContactDistance L (s⁻¹ * u) ^ α * h m n L (s⁻¹ * u) ≤
      ∫ u in Iic (s * (L / 2)), leftWeightedTransformedProfile m n α u := by
    rw [← integral_const_mul]
    exact hmono
  have hfactor :
      ∫ u in Iic (s * (L / 2)),
        twoContactDistance L (s⁻¹ * u) ^ α * h m n L (s⁻¹ * u) ≤
      s⁻¹ ^ α * ∫ u in Iic (s * (L / 2)), leftWeightedTransformedProfile m n α u := by
    calc
      _ = (s ^ α)⁻¹ *
          (s ^ α * ∫ u in Iic (s * (L / 2)),
            twoContactDistance L (s⁻¹ * u) ^ α * h m n L (s⁻¹ * u)) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hs α)]
      _ ≤ (s ^ α)⁻¹ * ∫ u in Iic (s * (L / 2)),
          leftWeightedTransformedProfile m n α u := by
        exact mul_le_mul_of_nonneg_left hscaledIntegral
          (inv_nonneg.mpr (Real.rpow_nonneg hs.le α))
      _ = _ := by rw [← Real.inv_rpow hs.le]
  rw [integral_Iic_comp_leftPowerScale (hL := hL) m n]
  have hfinal := mul_le_mul_of_nonneg_left hfactor (inv_nonneg.mpr hs.le)
  simpa only [s, mul_assoc] using hfinal

#print axioms integrableOn_leftWeightedTransformedProfile_Iic
#print axioms integral_Iic_nearestContact_rpow_mul_h_le_leftWeightedTransformedProfile

end

end VPSP.R4BranchAdaptedLeftWeightedHalflineIntegralTransportAtom20260924
