import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative
import Research.NoiseSelectedRectification.P2NSRSPeriodicTaylorCertificate
import Research.NoiseSelectedRectification.P2NSRSGaussianPriorCompatibility
import Research.NoiseSelectedRectification.P2NSRSGaussianDensityPrior
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionFullRescaledLaw
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionAmbientLaw

/-!
# Exact periodic calibration between P1 and NSR-S

The P1 periodic posterior theorem was proved on raw product coordinates,
whereas NSR-S uses the Euclidean `Plane` ambient.  This module proves the
pointwise identities which make that relationship substantive: after the
explicit coordinate transport, the forward residual, its squared energy, the
Gaussian factor, and the finite-noise likelihood are exactly the P1 objects.

The coordinate transport is additionally proved Lebesgue-volume preserving.
What remains deliberately outside this module is the normalized
`withDensity` posterior pushforward (including its normalising constant) and
any generic nonlinear coarea conclusion.  Thus the periodic calibration is
strong enough to support a later exact posterior transport, but does not use
P1's concrete law as a shortcut around the still-open generic NSR-S step.
-/

namespace VPSP.P2NSRSPeriodicP1Calibration

open MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionFullRescaledLaw
open VPSP.P1PeriodicMixedCodimensionAmbientLaw
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicTaylorCertificate
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

/-- The measurable coordinate equivalence underlying `pairToPlane`: first
turn a pair into a two-coordinate function, then equip it with its Euclidean
`L²` norm.  Unlike the raw product norm, this is volume preserving. -/
noncomputable def periodicPairToPlaneMeasurableEquiv :
  (ℝ × ℝ) ≃ᵐ Plane :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

/-- The measure equivalence is definitionally the coordinate transport used
by the NSR-S periodic witness. -/
theorem periodicPairToPlaneMeasurableEquiv_apply (z : ℝ × ℝ) :
    periodicPairToPlaneMeasurableEquiv z = pairToPlane z := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [periodicPairToPlaneMeasurableEquiv, pairToPlane]

/-- The literal product-to-Euclidean coordinate transport preserves Lebesgue
volume.  This is an exact finite-dimensional statement, not an appeal to a
generic coarea theorem. -/
theorem measurePreserving_pairToPlane :
    MeasurePreserving pairToPlane volume volume := by
  have hpair : MeasurePreserving
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm
  have heuclidean : MeasurePreserving
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have htransport : MeasurePreserving periodicPairToPlaneMeasurableEquiv volume volume :=
    hpair.trans heuclidean
  have htransport_eq : pairToPlane = periodicPairToPlaneMeasurableEquiv := by
    funext z
    exact (periodicPairToPlaneMeasurableEquiv_apply z).symm
  rw [htransport_eq]
  exact htransport

/-- The literal coordinate transport is a measurable embedding, so its
volume-preserving identity is available directly to Bochner integrals. -/
theorem measurableEmbedding_pairToPlane : MeasurableEmbedding pairToPlane := by
  have htransport_eq : pairToPlane = periodicPairToPlaneMeasurableEquiv := by
    funext z
    exact (periodicPairToPlaneMeasurableEquiv_apply z).symm
  rw [htransport_eq]
  exact periodicPairToPlaneMeasurableEquiv.measurableEmbedding

/-- The NSR-S Euclidean forward map is exactly the explicit transport of the
P1 periodic residual. -/
theorem periodicPlaneForward_pairToPlane (z : ℝ × ℝ) :
    periodicPlaneForward (pairToPlane z) = pairToPlane (periodicMixedForward z) := by
  simp [periodicPlaneForward, planeToPair_pairToPlane]

/-- The periodic target is the Euclidean origin. -/
theorem periodicPlaneTarget_eq_zero : periodicPlaneTarget = 0 := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [periodicPlaneTarget, pairToPlane]

/-- The literal NSR-S residual agrees pointwise with the transported P1
residual.  This is stronger than equality of their zero fibres. -/
theorem periodicNSRS_residual_pairToPlane (z : ℝ × ℝ) :
    periodicNSRSSkeleton.residual (pairToPlane z) = pairToPlane (periodicMixedForward z) := by
  unfold NSRSFibreSkeleton.residual
  rw [show periodicNSRSSkeleton.forward = periodicPlaneForward by rfl,
    periodicPlaneForward_pairToPlane,
    show periodicNSRSSkeleton.target = periodicPlaneTarget by rfl,
    periodicPlaneTarget_eq_zero]
  simp

/-- Squared residual energy is invariant under the explicit coordinate
transport.  Thus no proxy energy enters the NSR-S periodic calibration. -/
theorem periodicNSRS_residualEnergy_pairToPlane (z : ℝ × ℝ) :
    residualEnergy periodicNSRSSkeleton (pairToPlane z) = periodicMixedEnergy z := by
  unfold residualEnergy periodicMixedEnergy
  rw [periodicNSRS_residual_pairToPlane, norm_sq_pairToPlane]

/-- The ambient NSR-S Gaussian factor is the P1 Gaussian factor after
transport.  P1 leaves the common normalising constant out; it cancels only
after the later normalized `withDensity` transport is written explicitly. -/
theorem periodicNSRS_gaussianWeight_pairToPlane (z : ℝ × ℝ) :
    periodicNSRSSkeleton.gaussianWeight (pairToPlane z) = periodicGaussianPrior z := by
  unfold NSRSFibreSkeleton.gaussianWeight periodicGaussianPrior
  rw [norm_sq_pairToPlane]

/-- The finite-noise NSR-S likelihood is exactly P1's physical likelihood at
the corresponding point. -/
theorem periodicNSRS_likelihood_pairToPlane (epsilon : ℝ) (z : ℝ × ℝ) :
    residualGaussianLikelihood periodicNSRSSkeleton epsilon (pairToPlane z) =
      periodicAmbientLikelihood epsilon z := by
  unfold residualGaussianLikelihood periodicAmbientLikelihood
  rw [periodicNSRS_residual_pairToPlane, norm_sq_pairToPlane]
  simp only [periodicMixedEnergy]

/-- The complete unnormalised volume-density kernel agrees pointwise.  This
is the usable calibration statement for later posterior transport work. -/
theorem periodicNSRS_volumeKernel_pairToPlane (epsilon : ℝ) (z : ℝ × ℝ) :
    periodicNSRSSkeleton.gaussianWeight (pairToPlane z) *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon (pairToPlane z) =
      periodicPosteriorDensity epsilon z := by
  rw [periodicNSRS_gaussianWeight_pairToPlane, periodicNSRS_likelihood_pairToPlane]
  rfl

/-- The unnormalised NSR-S volume evidence of the periodic calibration is
exactly P1's physical evidence.  This is an integral identity over genuine
Lebesgue measures, not a formal pointwise comparison. -/
theorem integral_periodicNSRS_volumeKernel_eq_periodicEvidence (epsilon : ℝ) :
    (∫ x : Plane,
      periodicNSRSSkeleton.gaussianWeight x *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
      periodicEvidence epsilon := by
  have hcov := measurePreserving_pairToPlane.integral_comp
    measurableEmbedding_pairToPlane
    (fun x : Plane => periodicNSRSSkeleton.gaussianWeight x *
      residualGaussianLikelihood periodicNSRSSkeleton epsilon x)
  rw [← hcov]
  unfold periodicEvidence
  apply integral_congr_ae
  filter_upwards with z
  exact periodicNSRS_volumeKernel_pairToPlane epsilon z

/-- With the concrete finite-dimensional Gaussian prior, the actual NSR-S
evidence differs from P1's unnormalised evidence by exactly the displayed
Gaussian normalising constant.  The next posterior-pushforward step can
therefore cancel a proved scalar rather than assume one. -/
theorem periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence
    (epsilon : ℝ) :
    (∫ x, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)) =
      standardGaussianNormalizingConstant 2 * periodicEvidence epsilon := by
  let prior := standardGaussianDensityPriorCompatibility periodicNSRSSkeleton
  have hprior := prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
    Set.univ MeasurableSet.univ epsilon
  have hprior_constant : prior.normalizingConstant = standardGaussianNormalizingConstant 2 := rfl
  rw [hprior_constant] at hprior
  simp only [MeasureTheory.setIntegral_univ] at hprior
  rw [hprior]
  calc
    (∫ x : Plane,
        (standardGaussianNormalizingConstant 2 * periodicNSRSSkeleton.gaussianWeight x) *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
        standardGaussianNormalizingConstant 2 *
          ∫ x : Plane, periodicNSRSSkeleton.gaussianWeight x *
            residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = standardGaussianNormalizingConstant 2 * periodicEvidence epsilon := by
      rw [integral_periodicNSRS_volumeKernel_eq_periodicEvidence]

/-- The finite-noise observable numerator transports with exactly the same
Gaussian scalar as the evidence.  No boundedness or limiting assertion is
used here: this is an exact integral identity at each noise level. -/
theorem periodicNSRS_standardGaussian_numerator_eq_normalizingConstant_mul_periodicNumerator
    (test : Plane → ℝ) (epsilon : ℝ) :
    (∫ x, test x * residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)) =
      standardGaussianNormalizingConstant 2 *
        ∫ z : ℝ × ℝ, test (pairToPlane z) * periodicPosteriorDensity epsilon z ∂volume := by
  let prior := standardGaussianDensityPriorCompatibility periodicNSRSSkeleton
  have hprior := prior.setIntegral_test_mul_residualGaussianLikelihood_eq_gaussianWeighted_volume
    Set.univ MeasurableSet.univ test epsilon
  have hprior_constant : prior.normalizingConstant = standardGaussianNormalizingConstant 2 := rfl
  rw [hprior_constant] at hprior
  simp only [MeasureTheory.setIntegral_univ] at hprior
  rw [hprior]
  calc
    (∫ x : Plane,
        (standardGaussianNormalizingConstant 2 * periodicNSRSSkeleton.gaussianWeight x) *
          (test x * residualGaussianLikelihood periodicNSRSSkeleton epsilon x) ∂volume) =
        standardGaussianNormalizingConstant 2 *
          ∫ x : Plane, test x *
            (periodicNSRSSkeleton.gaussianWeight x *
              residualGaussianLikelihood periodicNSRSSkeleton epsilon x) ∂volume := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = standardGaussianNormalizingConstant 2 *
        ∫ z : ℝ × ℝ, test (pairToPlane z) * periodicPosteriorDensity epsilon z ∂volume := by
      congr 1
      have hcov := measurePreserving_pairToPlane.integral_comp
        measurableEmbedding_pairToPlane
        (fun x : Plane => test x *
          (periodicNSRSSkeleton.gaussianWeight x *
            residualGaussianLikelihood periodicNSRSSkeleton epsilon x))
      rw [← hcov]
      apply integral_congr_ae
      filter_upwards with z
      rw [periodicNSRS_volumeKernel_pairToPlane]

/-- After dividing by their genuine finite-noise evidences, the scalar from
the standard Gaussian prior cancels.  This is the exact posterior-expectation
transport for the periodic calibration; it is intentionally stated as a ratio
of true integrals until the generic NSR-S `withDensity` interface supplies
the corresponding clean-stratum instance. -/
theorem periodicNSRS_normalizedObservable_eq_periodicRatio
    (test : Plane → ℝ) (epsilon : ℝ) :
    ((∫ x, test x * residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)) /
      (∫ x, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2))) =
      (∫ z : ℝ × ℝ, test (pairToPlane z) * periodicPosteriorDensity epsilon z ∂volume) /
        periodicEvidence epsilon := by
  rw [periodicNSRS_standardGaussian_numerator_eq_normalizingConstant_mul_periodicNumerator,
    periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence]
  field_simp [standardGaussianNormalizingConstant_pos 2 |>.ne', (periodicEvidence_pos epsilon).ne']

/-- The periodic calibration's genuine finite-noise posterior, transported to
the NSR-S Euclidean ambient.  This is a true probability measure obtained by
mapping the already-normalized product-coordinate posterior; it does not
pretend to instantiate the still-open generic clean-stratum interface on the
rank-one sheet. -/
def periodicNSRSPosteriorMeasure (epsilon : ℝ) : Measure Plane :=
  Measure.map pairToPlane (periodicPosteriorMeasure epsilon)

/-- The transported periodic posterior retains its exact probability mass.
The proof uses the explicit measurable coordinate equivalence, not an
informal identification of product and Euclidean coordinates. -/
theorem periodicNSRSPosteriorMeasure_isProbability (epsilon : ℝ) :
    IsProbabilityMeasure (periodicNSRSPosteriorMeasure epsilon) := by
  unfold periodicNSRSPosteriorMeasure
  letI : IsProbabilityMeasure (periodicPosteriorMeasure epsilon) :=
    periodicPosteriorMeasure_isProbability epsilon
  exact Measure.isProbabilityMeasure_map measurableEmbedding_pairToPlane.measurable.aemeasurable

/-- Continuous observables of the transported finite-noise law are
exactly the original product-coordinate posterior observables.  The result
is stated before the NSR-S ratio comparison so the measure transport remains
separate from the likelihood algebra. -/
theorem integral_test_periodicNSRSPosteriorMeasure_eq_periodicWeight
    (test : Plane → ℝ) (hcontinuous : Continuous test) (epsilon : ℝ) :
    (∫ x, test x ∂periodicNSRSPosteriorMeasure epsilon) =
      ∫ z : ℝ × ℝ, test (pairToPlane z) * periodicPosteriorWeight epsilon z ∂volume := by
  unfold periodicNSRSPosteriorMeasure
  rw [integral_map measurableEmbedding_pairToPlane.measurable.aemeasurable
    hcontinuous.aestronglyMeasurable]
  unfold periodicPosteriorMeasure
  have hdensity_meas : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (periodicPosteriorWeight epsilon z)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_periodicPosteriorWeight epsilon)).measurable
  have hdensity_finite : ∀ᵐ z : ℝ × ℝ ∂volume,
      ENNReal.ofReal (periodicPosteriorWeight epsilon z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hdensity_meas hdensity_finite]
  have htoReal : ∀ z : ℝ × ℝ,
      (ENNReal.ofReal (periodicPosteriorWeight epsilon z)).toReal =
        periodicPosteriorWeight epsilon z := fun z =>
    ENNReal.toReal_ofReal (periodicPosteriorWeight_nonneg epsilon z)
  simp_rw [htoReal, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

/-- The actual NSR-S finite-noise posterior expectation agrees with the true
Gaussian-prior likelihood numerator divided by its true evidence.  Thus the
periodic positive instance is a genuine ambient posterior-law calibration,
not merely an equality between unnormalised kernels. -/
theorem integral_test_periodicNSRSPosteriorMeasure_eq_normalizedObservable
    (test : Plane → ℝ) (hcontinuous : Continuous test) (epsilon : ℝ) :
    (∫ x, test x ∂periodicNSRSPosteriorMeasure epsilon) =
      ((∫ x, test x * residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)) /
        (∫ x, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2))) := by
  rw [integral_test_periodicNSRSPosteriorMeasure_eq_periodicWeight test hcontinuous]
  rw [show (∫ z : ℝ × ℝ, test (pairToPlane z) * periodicPosteriorWeight epsilon z ∂volume) =
      (∫ z : ℝ × ℝ, test (pairToPlane z) * periodicPosteriorDensity epsilon z ∂volume) /
        periodicEvidence epsilon by
    unfold periodicPosteriorWeight
    rw [← MeasureTheory.integral_div]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    ring]
  exact (periodicNSRS_normalizedObservable_eq_periodicRatio test epsilon).symm

/-- The ambient selected law of the periodic P1 witness, transported to the
actual Euclidean NSR-S state space.  This is the proposed limiting law for
the same finite-noise `periodicNSRSPosteriorMeasure`, not a tagged proxy. -/
def periodicNSRSAmbientLimitMeasure : Measure Plane :=
  Measure.map pairToPlane periodicAmbientLimitMeasure

/-- The transported selected law is a genuine probability measure. -/
theorem periodicNSRSAmbientLimitMeasure_isProbability :
    IsProbabilityMeasure periodicNSRSAmbientLimitMeasure := by
  unfold periodicNSRSAmbientLimitMeasure
  letI : IsProbabilityMeasure periodicAmbientLimitMeasure :=
    periodicAmbientLimitMeasure_isProbability
  exact Measure.isProbabilityMeasure_map measurableEmbedding_pairToPlane.measurable.aemeasurable

/-- Continuous observables of the Euclidean NSR-S limit are exactly the
ambient P1 limit observables after the explicit coordinate transport. -/
theorem integral_test_periodicNSRSAmbientLimitMeasure_eq_periodicAmbientLimit
    (test : Plane → ℝ) (hcontinuous : Continuous test) :
    (∫ x, test x ∂periodicNSRSAmbientLimitMeasure) =
      ∫ z : ℝ × ℝ, test (pairToPlane z) ∂periodicAmbientLimitMeasure := by
  unfold periodicNSRSAmbientLimitMeasure
  rw [integral_map measurableEmbedding_pairToPlane.measurable.aemeasurable
    hcontinuous.aestronglyMeasurable]

/-- **Actual NSR-S periodic posterior selection.**  The true normalized
Gaussian-prior posterior on `Plane` converges on every unit
bounded-Lipschitz test to the transported sheet-selected probability law.
The proof uses the P1 ambient-law theorem only through exact finite-noise and
limit coordinate transports; no generic NSR-S coarea statement is assumed. -/
theorem periodicNSRSPosteriorMeasure_boundedLipschitzConverges_ambientLimit :
    BoundedLipschitzConverges periodicNSRSPosteriorMeasure
      periodicNSRSAmbientLimitMeasure := by
  intro test htest
  rw [integral_test_periodicNSRSAmbientLimitMeasure_eq_periodicAmbientLimit
    test htest.2.continuous]
  have hsource := periodicPosteriorWeight_ambient_test_tendsto_periodicAmbientLimitMeasure
    (fun z : ℝ × ℝ => test (pairToPlane z))
    (htest.2.continuous.comp contDiff_pairToPlane.continuous) 1
    (fun z => by simpa using htest.1 (pairToPlane z))
  apply Filter.Tendsto.congr' ?_ hsource
  filter_upwards with epsilon
  rw [integral_test_periodicNSRSPosteriorMeasure_eq_periodicWeight
    test htest.2.continuous]

end

end VPSP.P2NSRSPeriodicP1Calibration

#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRS_residual_pairToPlane
#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRS_residualEnergy_pairToPlane
#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRS_volumeKernel_pairToPlane
#print axioms VPSP.P2NSRSPeriodicP1Calibration.measurePreserving_pairToPlane
#print axioms VPSP.P2NSRSPeriodicP1Calibration.integral_periodicNSRS_volumeKernel_eq_periodicEvidence
#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence
#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRS_standardGaussian_numerator_eq_normalizingConstant_mul_periodicNumerator
#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRS_normalizedObservable_eq_periodicRatio
#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRSPosteriorMeasure_isProbability
#print axioms VPSP.P2NSRSPeriodicP1Calibration.integral_test_periodicNSRSPosteriorMeasure_eq_normalizedObservable
#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRSAmbientLimitMeasure_isProbability
#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRSPosteriorMeasure_boundedLipschitzConverges_ambientLimit
