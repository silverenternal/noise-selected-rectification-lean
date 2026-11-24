import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftHalflineMajorantAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftTransformedMajorantAtom20260924

/-!
# Indicator transport for the R4 left-halfline majorant

After the registered left-halfline majorant and dilation identity, the
earliest valid comparison is pointwise on the transported left halfline.
This file records that comparison, including its indicator form.  The
available fixed-profile integrability is only on `Ioi 0`, while the image of
the full left halfline is `Iic (s * (L / 2))`; hence no full-halfline integral
inequality is claimed here.
-/

namespace VPSP.R4BranchAdaptedLeftHalflineIndicatorTransportAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedLeftHalflineMajorantAtom20260924
open VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924
open VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924

/-- On the exact transported image of the left midpoint halfline, the actual
kernel is dominated by the fixed transformed profile. -/
theorem scaled_h_le_leftTransformedMajorant {m n : ℕ} {L u : ℝ}
    (hL : 0 < L) (hm : 0 < m)
    (hu : u ∈ Iic (leftPowerScale L m n * (L / 2))) :
    h m n L ((leftPowerScale L m n)⁻¹ * u) ≤ leftTransformedMajorant m n u := by
  have hs : 0 < leftPowerScale L m n := leftPowerScale_pos hL
  have hy : (leftPowerScale L m n)⁻¹ * u ∈ Iic (L / 2) :=
    (inv_mul_mem_Iic_iff hs).mpr hu
  calc
    h m n L ((leftPowerScale L m n)⁻¹ * u) ≤
        Real.exp
          (-(((leftPowerScale L m n)⁻¹ * u) ^ (2 * m) * (L / 2) ^ (2 * n)) / 2) :=
      h_le_left_halfline_majorant hL hy
    _ = leftTransformedMajorant m n u :=
      left_majorant_scaled_eq_transformed hL hm

/-- Multiplying the transported comparison by the exact left-halfline
indicator gives the form required by a future monotonicity-of-integrals
application. -/
theorem indicator_scaled_h_le_indicator_leftTransformedMajorant {m n : ℕ}
    {L : ℝ} (hL : 0 < L) (hm : 0 < m) :
    (Iic (leftPowerScale L m n * (L / 2))).indicator
        (fun u : ℝ => h m n L ((leftPowerScale L m n)⁻¹ * u)) ≤
      (Iic (leftPowerScale L m n * (L / 2))).indicator
        (leftTransformedMajorant m n) := by
  intro u
  by_cases hu : u ∈ Iic (leftPowerScale L m n * (L / 2))
  · simp only [indicator_of_mem hu]
    exact scaled_h_le_leftTransformedMajorant hL hm hu
  · simp [hu]

/-- Reflection transports positive-ray profile integrability to the negative
ray because the transformed profile has an even exponent. -/
theorem integrableOn_leftTransformedMajorant_Iio {m n : ℕ} (hm : 0 < m) :
    IntegrableOn (leftTransformedMajorant m n) (Iio 0) := by
  have hp := integrableOn_leftTransformedMajorant_Ioi (n := n) hm
  have hneg :=
    (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding).2 hp
  rw [show (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext; simp] at hneg
  convert hneg using 1
  funext u
  unfold leftTransformedMajorant
  congr 2
  rw [neg_pow]
  simp

/-- The transformed profile is integrable on every left halfline with a
nonnegative endpoint. -/
theorem integrableOn_leftTransformedMajorant_Iic {m n : ℕ} {a : ℝ}
    (hm : 0 < m) (ha : 0 ≤ a) :
    IntegrableOn (leftTransformedMajorant m n) (Iic a) := by
  have hneg : IntegrableOn (leftTransformedMajorant m n) (Iio 0) :=
    integrableOn_leftTransformedMajorant_Iio hm
  have hcompact : IntegrableOn (leftTransformedMajorant m n) (Icc 0 a) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold leftTransformedMajorant
    fun_prop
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
  exact hneg.union hcompact

/-- The actual R4 kernel on the whole left midpoint halfline is bounded by
the transported transformed-profile integral.  This is a one-sided bound
only; it does not assemble the two branches or display (13). -/
theorem integral_Iic_h_le_leftTransformedMajorant {m n : ℕ} {L : ℝ}
    (hL : 0 < L) (hm : 0 < m) :
    (∫ y in Iic (L / 2), h m n L y) ≤
      (leftPowerScale L m n)⁻¹ *
        ∫ u in Iic (leftPowerScale L m n * (L / 2)),
          leftTransformedMajorant m n u := by
  let s := leftPowerScale L m n
  have hs : 0 < s := leftPowerScale_pos hL
  have hendpoint : 0 ≤ s * (L / 2) := by positivity
  have hprofile : IntegrableOn (leftTransformedMajorant m n) (Iic (s * (L / 2))) :=
    integrableOn_leftTransformedMajorant_Iic hm hendpoint
  have hscaled : IntegrableOn (fun u : ℝ => h m n L (s⁻¹ * u)) (Iic (s * (L / 2))) := by
    apply Integrable.mono' hprofile
    · unfold h
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (h_nonneg m n L (s⁻¹ * u))]
      simpa only [s] using scaled_h_le_leftTransformedMajorant (n := n) hL hm hu
  have hmono :
      (∫ u in Iic (s * (L / 2)), h m n L (s⁻¹ * u)) ≤
        ∫ u in Iic (s * (L / 2)), leftTransformedMajorant m n u := by
    apply integral_mono_ae hscaled hprofile
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    simpa only [s] using scaled_h_le_leftTransformedMajorant (n := n) hL hm hu
  rw [integral_Iic_comp_leftPowerScale (hL := hL) m n]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hs.le)

#print axioms scaled_h_le_leftTransformedMajorant
#print axioms indicator_scaled_h_le_indicator_leftTransformedMajorant
#print axioms integrableOn_leftTransformedMajorant_Iio
#print axioms integrableOn_leftTransformedMajorant_Iic
#print axioms integral_Iic_h_le_leftTransformedMajorant

end

end VPSP.R4BranchAdaptedLeftHalflineIndicatorTransportAtom20260924
