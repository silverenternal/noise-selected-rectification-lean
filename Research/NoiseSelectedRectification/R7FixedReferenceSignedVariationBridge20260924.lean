import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Research.NoiseSelectedRectification.R7SignedMeasureVariationAPIAtom20260923
import Research.NoiseSelectedRectification.R7PhysicalPosteriorCoordinateTVBridge20260923

/-!
# Fixed-reference density L1 to signed variation bridge

This generic interface concerns real integrable densities on one fixed
reference measure.  It identifies the variation of their signed vector-measure
difference with the L1 norm.  A separate bridge to differences of positive
`withDensity` measures requires the nonnegative-density and finite-mass
identifications made explicit below; no moving R7 escape reference appears.
-/

namespace VPSP.R7FixedReferenceSignedVariationBridge20260924

open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Signed vector-measure difference represented directly by a real density on
one fixed reference. -/
def realDensitySignedDifference {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p q : X → ℝ) : SignedMeasure X :=
  μ.withDensityᵥ (p - q)

/-- Half the total variation mass of that density-defined signed difference. -/
def realDensitySignedHalfVariation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p q : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((realDensitySignedDifference μ p q).variation Set.univ).toReal

/-- The signed total variation of an integrable real density difference is
exactly its real L1 norm. -/
theorem realDensitySignedHalfVariation_eq_half_l1
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p q : X → ℝ)
    (hp : Integrable p μ) (hq : Integrable q μ) :
    realDensitySignedHalfVariation μ p q =
      (1 / 2 : ℝ) * ∫ x, ‖p x - q x‖ ∂μ := by
  unfold realDensitySignedHalfVariation realDensitySignedDifference
  rw [Measure.variation_withDensityᵥ (hp.sub hq)]
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnorm : Integrable (fun x => ‖p x - q x‖) μ := (hp.sub hq).norm
  have hnonneg : 0 ≤ᵐ[μ] fun x => ‖p x - q x‖ := ae_of_all _ fun _ => norm_nonneg _
  have hcov := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hnorm hnonneg
  simp_rw [Pi.sub_apply, ← ofReal_norm]
  rw [← hcov, ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]


/-- Positive measures generated from real densities on a fixed reference. -/
abbrev realDensityMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : X → ℝ) : Measure X :=
  μ.withDensity fun x => ENNReal.ofReal (p x)

/-- Under pointwise nonnegativity, Mathlib's signed difference of the two
positive density measures is exactly the density-defined signed difference. -/
theorem realDensityMeasure_signed_sub_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p q : X → ℝ)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x) :
    letI : IsFiniteMeasure (realDensityMeasure μ p) :=
      isFiniteMeasure_withDensity_ofReal hp.hasFiniteIntegral
    letI : IsFiniteMeasure (realDensityMeasure μ q) :=
      isFiniteMeasure_withDensity_ofReal hq.hasFiniteIntegral
    (realDensityMeasure μ p).toSignedMeasure -
      (realDensityMeasure μ q).toSignedMeasure = realDensitySignedDifference μ p q := by
  letI : IsFiniteMeasure (realDensityMeasure μ p) :=
    isFiniteMeasure_withDensity_ofReal hp.hasFiniteIntegral
  letI : IsFiniteMeasure (realDensityMeasure μ q) :=
    isFiniteMeasure_withDensity_ofReal hq.hasFiniteIntegral
  have hpfin : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable
      (ae_of_all _ fun x => hp_nonneg x)).mpr hp
  have hqfin : (∫⁻ x, ENNReal.ofReal (q x) ∂μ) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hq.aestronglyMeasurable
      (ae_of_all _ fun x => hq_nonneg x)).mpr hq
  have hp_signed : μ.withDensityᵥ p = (realDensityMeasure μ p).toSignedMeasure := by
    calc
      μ.withDensityᵥ p = μ.withDensityᵥ (fun x => (ENNReal.ofReal (p x)).toReal) := by
        apply WithDensityᵥEq.congr_ae
        exact ae_of_all _ fun x => (ENNReal.toReal_ofReal (hp_nonneg x)).symm
      _ = (realDensityMeasure μ p).toSignedMeasure :=
        MeasureTheory.withDensityᵥ_toReal hp.aestronglyMeasurable.aemeasurable.ennreal_ofReal hpfin
  have hq_signed : μ.withDensityᵥ q = (realDensityMeasure μ q).toSignedMeasure := by
    calc
      μ.withDensityᵥ q = μ.withDensityᵥ (fun x => (ENNReal.ofReal (q x)).toReal) := by
        apply WithDensityᵥEq.congr_ae
        exact ae_of_all _ fun x => (ENNReal.toReal_ofReal (hq_nonneg x)).symm
      _ = (realDensityMeasure μ q).toSignedMeasure :=
        MeasureTheory.withDensityᵥ_toReal hq.aestronglyMeasurable.aemeasurable.ennreal_ofReal hqfin
  rw [← hp_signed, ← hq_signed, ← MeasureTheory.withDensityᵥ_sub hp hq]
  rfl

/-- The project's density functional is the signed half variation of the
signed density difference.  This does not identify a difference of positive
measures unless the separate nonnegative-density hypotheses are supplied. -/
theorem realDensitySignedHalfVariation_eq_physicalDensityTV
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p q : X → ℝ)
    (hp : Integrable p μ) (hq : Integrable q μ) :
    realDensitySignedHalfVariation μ p q =
      VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923.physicalDensityTV μ p q :=
  realDensitySignedHalfVariation_eq_half_l1 μ p q hp hq

end
end VPSP.R7FixedReferenceSignedVariationBridge20260924

#print axioms VPSP.R7FixedReferenceSignedVariationBridge20260924.realDensitySignedHalfVariation_eq_half_l1
#print axioms VPSP.R7FixedReferenceSignedVariationBridge20260924.realDensityMeasure_signed_sub_eq

#print axioms VPSP.R7FixedReferenceSignedVariationBridge20260924.realDensitySignedHalfVariation_eq_physicalDensityTV
