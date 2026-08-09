import Research.NoiseSelectedRectification.RadialTwistPreterminalPhysicalAllocation
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseVelocity

/-!
# Exact preterminal components of the genuine source integrals

This file attaches the literal regular/caustic/exterior source allocation to
the actual positive-refresh scalar kernel and vector numerator integrand.
The main result is an exact three-piece Bochner reassembly for every
integrable source function, followed by the concrete vector-numerator
specialization.  It does not identify the scalar real source integral with the
ENNReal target-side denominator; that change-of-measure identity remains a
separate R0 bridge and must not be silently assumed.
-/

namespace VPSP.RadialTwistPreterminalPhysicalComponents

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistPreterminalPhysicalAllocation
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus

noncomputable section

/-- The scalar positive-refresh source kernel on an arbitrary physical source
piece. -/
def preterminalScalarComponent (κ c t : ℝ) (z : ℝ × ℝ)
    (source : Set (ℝ × ℝ)) : ℝ :=
  ∫ x in source,
    additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t x) z ∂standardGaussianMeasure

/-- The true vector posterior-numerator integrand on an arbitrary physical
source piece. -/
def preterminalVectorComponent (κ c t : ℝ) (z : ℝ × ℝ)
    (source : Set (ℝ × ℝ)) : ℝ × ℝ :=
  ∫ x in source, posteriorNumeratorIntegrand κ c t z x ∂standardGaussianMeasure

/-- A physical source integral over the preterminal allocation reassembles
exactly, with no omitted boundary or finite truncation. -/
theorem setIntegral_preterminal_three_way
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : ℝ) (hκ : 0 < κ) (f : (ℝ × ℝ) → E)
    (hf : Integrable f standardGaussianMeasure) :
    (∫ x, f x ∂standardGaussianMeasure) =
      (∫ x in preterminalRegularSourceSet κ, f x ∂standardGaussianMeasure) +
        (∫ x in preterminalCausticSourceSet κ, f x ∂standardGaussianMeasure) +
          ∫ x in preterminalExteriorSourceSet, f x ∂standardGaussianMeasure := by
  let regular := preterminalRegularSourceSet κ
  let caustic := preterminalCausticSourceSet κ
  let exterior := preterminalExteriorSourceSet
  have hregular : MeasurableSet regular := by
    simpa [regular] using measurableSet_preterminalRegularSourceSet κ
  have hcaustic : MeasurableSet caustic := by
    simpa [caustic] using measurableSet_preterminalCausticSourceSet κ
  have hexterior : MeasurableSet exterior := by
    simpa [exterior] using measurableSet_preterminalExteriorSourceSet
  have hregular_caustic : Disjoint regular caustic := by
    simpa [regular, caustic] using disjoint_preterminalRegular_caustic κ
  have hremote_exterior : Disjoint (regular ∪ caustic) exterior := by
    rw [Set.disjoint_left]
    intro x hxRemote hxExterior
    rcases hxRemote with hxRegular | hxCaustic
    · exact (disjoint_preterminalExterior_regular κ).le_bot ⟨hxExterior, hxRegular⟩
    · exact (disjoint_preterminalExterior_caustic hκ).le_bot
        ⟨hxExterior, hxCaustic⟩
  have hremote : MeasurableSet (regular ∪ caustic) := hregular.union hcaustic
  have hpartition : (regular ∪ caustic) ∪ exterior = Set.univ := by
    simpa [regular, caustic, exterior] using preterminal_source_partition κ
  have hab :
      (∫ x in regular ∪ caustic, f x ∂standardGaussianMeasure) =
        (∫ x in regular, f x ∂standardGaussianMeasure) +
          ∫ x in caustic, f x ∂standardGaussianMeasure := by
    exact MeasureTheory.setIntegral_union hregular_caustic hcaustic
      hf.integrableOn hf.integrableOn
  have habc :
      (∫ x in (regular ∪ caustic) ∪ exterior, f x ∂standardGaussianMeasure) =
        (∫ x in regular ∪ caustic, f x ∂standardGaussianMeasure) +
          ∫ x in exterior, f x ∂standardGaussianMeasure := by
    exact MeasureTheory.setIntegral_union hremote_exterior hexterior
      hf.integrableOn hf.integrableOn
  calc
    (∫ x, f x ∂standardGaussianMeasure) =
        ∫ x in (regular ∪ caustic) ∪ exterior, f x ∂standardGaussianMeasure := by
          rw [hpartition, setIntegral_univ]
    _ = _ := by rw [habc, hab]

/-- The true vector numerator is exactly the sum over the physical regular,
caustic, and exterior components. -/
theorem posteriorNumerator_eq_preterminalVectorComponents
    {κ c t : ℝ} (hκ : 0 < κ) (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    posteriorNumerator κ c t z =
      preterminalVectorComponent κ c t z (preterminalRegularSourceSet κ) +
        preterminalVectorComponent κ c t z (preterminalCausticSourceSet κ) +
          preterminalVectorComponent κ c t z preterminalExteriorSourceSet := by
  unfold posteriorNumerator preterminalVectorComponent
  exact setIntegral_preterminal_three_way κ hκ (posteriorNumeratorIntegrand κ c t z)
    (posteriorNumeratorIntegrand_integrable hc ht z)

/-- The scalar positive-refresh source kernel has the same exact physical
three-piece split.  This is intentionally stated before any target-side
denominator conversion. -/
theorem scalarSourceKernel_eq_preterminalScalarComponents
    {κ c t : ℝ} (hκ : 0 < κ) (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    (∫ x,
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) z ∂standardGaussianMeasure) =
      preterminalScalarComponent κ c t z (preterminalRegularSourceSet κ) +
        preterminalScalarComponent κ c t z (preterminalCausticSourceSet κ) +
          preterminalScalarComponent κ c t z preterminalExteriorSourceSet := by
  unfold preterminalScalarComponent
  exact setIntegral_preterminal_three_way κ hκ _
    (additiveGaussianKernelReal_integrable_source
      (ouPosteriorVariance_pos hc ht) κ c t z)

end

end VPSP.RadialTwistPreterminalPhysicalComponents

#print axioms VPSP.RadialTwistPreterminalPhysicalComponents.setIntegral_preterminal_three_way
#print axioms VPSP.RadialTwistPreterminalPhysicalComponents.posteriorNumerator_eq_preterminalVectorComponents
#print axioms VPSP.RadialTwistPreterminalPhysicalComponents.scalarSourceKernel_eq_preterminalScalarComponents
