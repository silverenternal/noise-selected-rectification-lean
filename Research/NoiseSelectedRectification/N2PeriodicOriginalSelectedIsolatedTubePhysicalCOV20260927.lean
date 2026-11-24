import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedScaledDensity20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicP1Calibration

/-! Exact finite-noise transport of a literal original selected isolated-label
slice in one fixed isolated tube. The set is an intersection with the original
selected subunion, not a replacement atlas cell. -/

namespace VPSP.N2PeriodicOriginalSelectedIsolatedTubePhysicalCOV20260927

open Filter Set MeasureTheory Topology
open VPSP.P1TwoVariableTubeJacobian
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedScaledDensity20260927

noncomputable section

def originalSelectedIsolatedTubePlaneSlice
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (k : ℤ) : Set Plane :=
  originalSelectedIsolatedLabelUnion hnonescape hne ∩
    (planeToPair ⁻¹' periodicIsolatedTube k)

theorem measurableSet_originalSelectedIsolatedTubePlaneSlice
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (k : ℤ) :
    MeasurableSet (originalSelectedIsolatedTubePlaneSlice hnonescape hne k) := by
  unfold originalSelectedIsolatedTubePlaneSlice
  exact (measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne).inter
    ((measurableSet_periodicIsolatedTube k).preimage continuous_planeToPair.measurable)

/-- The ordinary restricted physical likelihood integral is exactly the
corresponding product-coordinate integral for any Borel physical region. -/
theorem periodicGaussian_setIntegral_eq_pairIntegral
    (R : Set Plane) (hR : MeasurableSet R) (epsilon : ℝ) :
    (∫ x in R, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      periodicStandardGaussianPrior) =
      standardGaussianNormalizingConstant 2 *
        ∫ z in pairToPlane ⁻¹' R,
          periodicPosteriorDensity epsilon z ∂volume := by
  let prior := standardGaussianDensityPriorCompatibility periodicNSRSSkeleton
  have hprior := prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
    R hR epsilon
  have hc : prior.normalizingConstant = standardGaussianNormalizingConstant 2 := rfl
  rw [hc] at hprior
  rw [show periodicStandardGaussianPrior =
    gaussianDensityPrior periodicNSRSSkeleton
      (standardGaussianNormalizingConstant 2) by rfl]
  rw [hprior]
  have hcov := measurePreserving_pairToPlane.integral_comp
    measurableEmbedding_pairToPlane
    (R.indicator (fun x : Plane => periodicNSRSSkeleton.gaussianWeight x *
      residualGaussianLikelihood periodicNSRSSkeleton epsilon x))
  have hpre : MeasurableSet (pairToPlane ⁻¹' R) :=
    hR.preimage measurableEmbedding_pairToPlane.measurable
  calc
    (∫ x in R,
      (standardGaussianNormalizingConstant 2 * periodicNSRSSkeleton.gaussianWeight x) *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
      standardGaussianNormalizingConstant 2 *
        ∫ x in R, periodicNSRSSkeleton.gaussianWeight x *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun hR
        intro x hx
        ring
    _ = standardGaussianNormalizingConstant 2 *
        ∫ z in pairToPlane ⁻¹' R,
          periodicPosteriorDensity epsilon z ∂volume := by
      congr 1
      calc
        (∫ x in R, periodicNSRSSkeleton.gaussianWeight x *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
            ∫ x : Plane, R.indicator
              (fun x => periodicNSRSSkeleton.gaussianWeight x *
                residualGaussianLikelihood periodicNSRSSkeleton epsilon x) x ∂volume :=
          (integral_indicator hR).symm
        _ = ∫ z : ℝ × ℝ,
            R.indicator (fun x => periodicNSRSSkeleton.gaussianWeight x *
              residualGaussianLikelihood periodicNSRSSkeleton epsilon x)
              (pairToPlane z) ∂volume := hcov.symm
        _ = ∫ z : ℝ × ℝ, (pairToPlane ⁻¹' R).indicator
            (fun z => periodicNSRSSkeleton.gaussianWeight (pairToPlane z) *
              residualGaussianLikelihood periodicNSRSSkeleton epsilon
                (pairToPlane z)) z ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          by_cases hz : pairToPlane z ∈ R <;> simp [Set.indicator, hz]
        _ = ∫ z in pairToPlane ⁻¹' R,
            periodicNSRSSkeleton.gaussianWeight (pairToPlane z) *
              residualGaussianLikelihood periodicNSRSSkeleton epsilon
                (pairToPlane z) ∂volume := integral_indicator hpre
        _ = ∫ z in pairToPlane ⁻¹' R,
            periodicPosteriorDensity epsilon z ∂volume := by
          apply setIntegral_congr_fun hpre
          intro z hz
          exact periodicNSRS_volumeKernel_pairToPlane epsilon z

theorem originalSelectedIsolatedTube_likelihood_eq_pairIntegral
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (k : ℤ) (epsilon : ℝ) :
    (∫ x in originalSelectedIsolatedTubePlaneSlice hnonescape hne k,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        periodicStandardGaussianPrior) =
      standardGaussianNormalizingConstant 2 *
        ∫ z in periodicIsolatedTube k ∩
            (pairToPlane ⁻¹' originalSelectedIsolatedLabelUnion hnonescape hne),
          periodicPosteriorDensity epsilon z ∂volume := by
  rw [periodicGaussian_setIntegral_eq_pairIntegral _
    (measurableSet_originalSelectedIsolatedTubePlaneSlice hnonescape hne k) epsilon]
  have hset : pairToPlane ⁻¹'
      originalSelectedIsolatedTubePlaneSlice hnonescape hne k =
      periodicIsolatedTube k ∩
        (pairToPlane ⁻¹' originalSelectedIsolatedLabelUnion hnonescape hne) := by
    ext z
    simp only [originalSelectedIsolatedTubePlaneSlice, mem_preimage,
      mem_inter_iff, planeToPair_pairToPlane]
    tauto
  rw [hset]

/-- The same literal selected slice, now in root-centred scaled coordinates.
This is an exact identity at positive finite noise, including the selected
owner indicator. -/
theorem originalSelectedIsolatedTube_pairIntegral_eq_scaledDensity
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (k : ℤ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in periodicIsolatedTube k ∩
        (pairToPlane ⁻¹' originalSelectedIsolatedLabelUnion hnonescape hne),
      periodicPosteriorDensity epsilon z ∂volume) =
      epsilon ^ 2 * ∫ p : ℝ × ℝ,
        originalSelectedIsolatedScaledDensity hnonescape hne k epsilon p ∂volume := by
  let S : Set (ℝ × ℝ) :=
    pairToPlane ⁻¹' originalSelectedIsolatedLabelUnion hnonescape hne
  let g : ℝ × ℝ → ℝ := periodicPosteriorDensity epsilon
  have hS : MeasurableSet S :=
    (measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne).preimage
      measurableEmbedding_pairToPlane.measurable
  have htranslation := integralOn_periodicIsolatedTubeImage_eq_comp k
    isolatedCoordinateOpenBox measurableSet_isolatedCoordinateOpenBox
      (S.indicator g)
  rw [isolatedTranslation_image_openBox] at htranslation
  have hrescaling := integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (isolatedRescaling epsilon) (fun _ => isolatedRescalingDerivative epsilon)
    (isolatedScaledWindow epsilon) (measurableSet_isolatedScaledWindow epsilon)
    (fun p _ => (hasFDerivAt_isolatedRescaling epsilon p).hasFDerivWithinAt)
    ((isolatedRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (fun z => S.indicator g (periodicIsolatedTubeCoordinate k z))
  rw [isolatedRescaling_image_window (ne_of_gt hepsilon)] at hrescaling
  calc
    (∫ z in periodicIsolatedTube k ∩ S, g z ∂volume) =
      ∫ z in periodicIsolatedTube k, S.indicator g z ∂volume :=
        (setIntegral_indicator hS).symm
    _ = ∫ z in isolatedCoordinateOpenBox,
      S.indicator g (periodicIsolatedTubeCoordinate k z) ∂volume :=
        htranslation
    _ = ∫ p in isolatedScaledWindow epsilon,
      |(isolatedRescalingDerivative epsilon).det| *
        S.indicator g
          (periodicIsolatedTubeCoordinate k (isolatedRescaling epsilon p)) ∂volume :=
        hrescaling
    _ = epsilon ^ 2 * ∫ p in isolatedScaledWindow epsilon,
      originalSelectedIsolatedScaledDensity hnonescape hne k epsilon p ∂volume := by
      rw [isolatedRescalingDerivative_det, abs_of_pos (sq_pos_of_pos hepsilon),
        ← integral_const_mul]
      apply setIntegral_congr_fun (measurableSet_isolatedScaledWindow epsilon)
      intro p hp
      by_cases howner : pairToPlane (periodicIsolatedTubeCoordinate k
          (epsilon * p.1, epsilon * p.2)) ∈
          originalSelectedIsolatedLabelUnion hnonescape hne
      · have hSowner : periodicIsolatedTubeCoordinate k
            (isolatedRescaling epsilon p) ∈ S := by
          simpa only [S, mem_preimage, isolatedRescaling] using howner
        simp only [Set.indicator_of_mem hSowner]
        simp only [originalSelectedIsolatedScaledDensity,
          Set.indicator_of_mem howner, isolatedScaledDensity,
          Set.indicator_of_mem hp]
        simpa only [g, isolatedRescaling] using
          congrArg (fun x : ℝ => epsilon ^ 2 * x)
            (isolatedScaled_posterior_identity k (ne_of_gt hepsilon) p)
      · have hSowner : periodicIsolatedTubeCoordinate k
            (isolatedRescaling epsilon p) ∉ S := by
          simpa only [S, mem_preimage, isolatedRescaling] using howner
        simp only [Set.indicator_of_notMem hSowner,
          originalSelectedIsolatedScaledDensity,
          Set.indicator_of_notMem howner]
    _ = epsilon ^ 2 * ∫ p : ℝ × ℝ,
        originalSelectedIsolatedScaledDensity hnonescape hne k epsilon p ∂volume := by
      congr 1
      rw [← integral_indicator (measurableSet_isolatedScaledWindow epsilon)]
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ isolatedScaledWindow epsilon
      · simp only [Set.indicator_of_mem hp]
      · simp only [Set.indicator_of_notMem hp]
        simp [originalSelectedIsolatedScaledDensity, isolatedScaledDensity,
          Set.indicator_of_notMem hp]

theorem originalSelectedIsolatedTube_likelihood_eq_scaledDensity
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (k : ℤ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in originalSelectedIsolatedTubePlaneSlice hnonescape hne k,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        periodicStandardGaussianPrior) =
      standardGaussianNormalizingConstant 2 * epsilon ^ 2 *
        ∫ p : ℝ × ℝ,
          originalSelectedIsolatedScaledDensity hnonescape hne k epsilon p ∂volume := by
  rw [originalSelectedIsolatedTube_likelihood_eq_pairIntegral hnonescape hne k epsilon,
    originalSelectedIsolatedTube_pairIntegral_eq_scaledDensity hnonescape hne k hepsilon]
  ring

/-- Numerical second-order coefficient of the literal original selected
isolated-label slice inside one fixed isolated tube. -/
theorem originalSelectedIsolatedTube_secondOrder_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (i : ℕ) :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      ∫ x in originalSelectedIsolatedTubePlaneSlice hnonescape hne
          (periodicIsolatedIndex i),
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          periodicStandardGaussianPrior)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-((periodicIsolatedIndex i : ℝ) ^ 2 + 1) / 2) / Real.pi)) := by
  have hlimit :=
    (originalSelectedIsolatedScaledDensity_integral_tendsto
      hnonescape hne i).const_mul (standardGaussianNormalizingConstant 2)
  have heq : (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      ∫ x in originalSelectedIsolatedTubePlaneSlice hnonescape hne
          (periodicIsolatedIndex i),
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          periodicStandardGaussianPrior) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ,
          originalSelectedIsolatedScaledDensity hnonescape hne
            (periodicIsolatedIndex i) epsilon p ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [originalSelectedIsolatedTube_likelihood_eq_scaledDensity
      hnonescape hne _ hpos]
    field_simp [ne_of_gt hpos]
  have hnormalized : standardGaussianNormalizingConstant 2 *
      (∫ p : ℝ × ℝ,
        isolatedScaledLimitKernel (periodicIsolatedIndex i) p ∂volume) =
      Real.exp (-((periodicIsolatedIndex i : ℝ) ^ 2 + 1) / 2) / Real.pi := by
    rw [integral_isolatedScaledLimitKernel]
    unfold standardGaussianNormalizingConstant
    norm_num
    field_simp [Real.pi_ne_zero]
  rw [← hnormalized]
  exact hlimit.congr' heq.symm

#print axioms periodicGaussian_setIntegral_eq_pairIntegral
#print axioms originalSelectedIsolatedTube_likelihood_eq_pairIntegral
#print axioms originalSelectedIsolatedTube_pairIntegral_eq_scaledDensity
#print axioms originalSelectedIsolatedTube_secondOrder_tendsto

end
end VPSP.N2PeriodicOriginalSelectedIsolatedTubePhysicalCOV20260927
