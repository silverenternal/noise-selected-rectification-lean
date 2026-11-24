import Research.NoiseSelectedRectification.N2PeriodicSelectedIsolatedRootLanding20260927
import Research.NoiseSelectedRectification.N2FullImageGaussianGqSufficient20260927
import Research.NoiseSelectedRectification.N2GaussianTangentTranslationEnvelope20260926

/-! Full original isolated-owner finite-noise charge through the positive
global tangent Gaussian. Nonempty disjointified owners retain their roots;
the tangent kernel is zero and the entire zero-section area density is one. -/

namespace VPSP.N2PeriodicSelectedIsolatedFullCellGq20260927
set_option maxHeartbeats 2000000

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSNormalGaussianIntegrability
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicNormalGram
open VPSP.P2LinearProductRescaling
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.N2PeriodicSelectedIsolatedAreaFloor20260927
open VPSP.N2PeriodicSelectedIsolatedRootLanding20260927
open VPSP.N2FullImageGaussianGqSufficient20260927
open VPSP.N2GaussianTangentTranslationEnvelope20260926
open VPSP.P2NSRSPeriodicIsolatedRankSelectedAlgebra
open VPSP.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927

noncomputable section

/-- The real Gaussian tangent integral on the zero-dimensional isolated
kernel is charged to the intrinsic physical Gq of the same original owner. -/
theorem isolatedLabel_nonempty_tangentGaussian_le_sameCellGq
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k)
    (hcell : (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).Nonempty) :
    let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    ∃ K : ℝ, 0 ≤ K ∧
      (∫⁻ t : (fderiv ℝ
          (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker,
          ENNReal.ofReal (Real.exp (-‖t‖ ^ 2 / 4)) ∂volume) ≤
        ENNReal.ofReal K * ENNReal.ofReal Real.pi *
          (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
            ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility.1 z)
              ∂Measure.euclideanHausdorffMeasure 0) := by
  let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let T := selectedZeroNormalSection periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hx : x = pairToPlane (periodicIsolatedPoint k) :=
    originalSelected_isolatedLabel_has_rootCentre hnonescape hne n k hlabel
  have hker : (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker = ⊥ := by
    change (fderiv ℝ (derivativeRangeResidual periodicPlaneForward x) x).toLinearMap.ker = ⊥
    rw [hx]
    exact periodicIsolated_fderiv_derivativeRangeResidual_ker_eq_bot k
  have hdim : Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker = 0 := by
    rw [hker]
    simp
  letI : Subsingleton
      (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker :=
    Submodule.subsingleton_iff_eq_bot.mpr hker
  obtain ⟨hT, _⟩ := isolatedLabel_nonempty_owner_fullImage_tangentLanding
    hnonescape hne n k hlabel hcell
  have hlanding : (Set.univ : Set
      (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker) ⊆ T := by
    intro t _
    obtain ⟨s, hs⟩ := hT
    have heq : t = s := Subsingleton.elim _ _
    exact heq ▸ hs
  obtain ⟨K, hK, hreverse⟩ :=
    originalSelected_isolatedLabel_exists_reverseGaussian hnonescape hne n k hlabel
  have hgram : ∀ z ∈ nearLevelCanonicalAllocatedStratumSlice periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      periodicNSRSSkeleton.normalGram z ≤ Real.pi := by
    intro z hz
    have hzroot : z = pairToPlane (periodicIsolatedPoint k) := by
      have hzstratum := hz.2
      rw [hlabel] at hzstratum
      exact hzstratum
    rw [hzroot, periodicNSRSSkeleton_normalGram_at_isolatedPoint]
  have hcharge := fullImage_tangentGaussian_le_sameCellGq_of_landing_and_reverseArea
    q 0 periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    hdim Set.univ hlanding hK Real.pi_pos.le hreverse hgram
  refine ⟨K, hK, ?_⟩
  have hmeasure : (Measure.euclideanHausdorffMeasure 0 : Measure
      (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker) =
      volume := by
    simpa only [hdim] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V :=
        (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker))
  rw [hmeasure] at hcharge
  simpa only [setLIntegral_univ, mul_assoc] using hcharge

/-- A positive-noise, full-cell bound for a nonempty original isolated owner.
The coefficient is finite and explicit in that owner's determinant floor,
base norm, and the finite reverse-Gaussian constant supplied by its bounded
physical source. The physical `G_q` charge uses the very same owner cell. -/
theorem isolatedLabel_nonempty_fullCellLikelihood_le_sameCellIntrinsicGq
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k)
    (hcell : (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).Nonempty)
    {mu : Measure Plane} (prior : GaussianPriorCompatibility periodicNSRSSkeleton mu)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv periodicNSRSSkeleton.forward
      (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    let A : ℝ := (linearProductHaarFactor L : ℝ) *
      (((selectedCellDeterminantFloor periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)⁻¹ *
        prior.normalizingConstant * Real.exp (‖x‖ ^ 2 / 2)) *
        epsilon ^ Module.finrank ℝ (fderiv ℝ periodicNSRSSkeleton.forward x).toLinearMap.range *
        (∫ a : (fderiv ℝ periodicNSRSSkeleton.forward x).toLinearMap.range,
          Real.exp (-‖a‖ ^ 2 / 2)))
    ∃ K : ℝ, 0 ≤ K ∧
      ENNReal.ofReal (∫ z in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂mu) ≤
        ENNReal.ofReal A * ENNReal.ofReal K * ENNReal.ofReal Real.pi *
          (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
            ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility.1 z)
              ∂Measure.euclideanHausdorffMeasure 0) := by
  let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv periodicNSRSSkeleton.forward
    (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  let A : ℝ := (linearProductHaarFactor L : ℝ) *
    (((selectedCellDeterminantFloor periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)⁻¹ *
      prior.normalizingConstant * Real.exp (‖x‖ ^ 2 / 2)) *
      epsilon ^ Module.finrank ℝ (fderiv ℝ periodicNSRSSkeleton.forward x).toLinearMap.range *
      (∫ a : (fderiv ℝ periodicNSRSSkeleton.forward x).toLinearMap.range,
        Real.exp (-‖a‖ ^ 2 / 2)))
  let G : (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker → ℝ :=
    fun t => Real.exp (-‖t‖ ^ 2 / 4)
  obtain ⟨K, hK, hcharge⟩ := isolatedLabel_nonempty_tangentGaussian_le_sameCellGq
    q hnonescape hne n k hlabel hcell
  have hG : Integrable G volume := by
    have h := integrable_realGaussian_norm (V :=
      (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker)
      (by norm_num : (0 : ℝ) < 1 / 4)
    convert h using 1
    funext t
    dsimp [G]
    congr 1
    ring
  have hnormal : 0 ≤ (∫ a : (fderiv ℝ periodicNSRSSkeleton.forward x).toLinearMap.range,
      Real.exp (-‖a‖ ^ 2 / 2)) := integral_nonneg (fun _ => Real.exp_nonneg _)
  have hA : 0 ≤ A := by
    dsimp [A]
    have hhaar := linearProductHaarFactor_pos L
    have hfloor := selectedCellDeterminantFloor_pos periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    have hprior := prior.normalizingConstant_pos
    positivity
  have hglobal : (∫ z in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂mu) ≤
      A * (∫ t, G t) := by
    simpa only [A, G, mul_assoc] using
      (selectedCell_likelihood_le_global_tangentGaussian_charge
        periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n prior hepsilon)
  have hconv : ENNReal.ofReal (∫ t, G t) =
      ∫⁻ t, ENNReal.ofReal (G t) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal hG
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
  refine ⟨K, hK, ?_⟩
  have hbound := ENNReal.ofReal_le_ofReal hglobal
  rw [ENNReal.ofReal_mul hA, hconv] at hbound
  calc
    _ ≤ ENNReal.ofReal A * (∫⁻ t, ENNReal.ofReal (G t) ∂volume) := hbound
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal K * ENNReal.ofReal Real.pi *
        (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility.1 z)
            ∂Measure.euclideanHausdorffMeasure 0)) := by
      apply mul_le_mul_right
      simpa only [G] using hcharge
    _ = _ := by ring

/-- Every original isolated-labelled selected owner, including an empty
duplicate owner, has a finite positive-noise charge to its own intrinsic
physical `G_q` slice. -/
theorem isolatedLabel_fullCellLikelihood_le_sameCellIntrinsicGq
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k)
    {mu : Measure Plane} (prior : GaussianPriorCompatibility periodicNSRSSkeleton mu)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv periodicNSRSSkeleton.forward
      (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    let A : ℝ := (linearProductHaarFactor L : ℝ) *
      (((selectedCellDeterminantFloor periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)⁻¹ *
        prior.normalizingConstant * Real.exp (‖x‖ ^ 2 / 2)) *
        epsilon ^ Module.finrank ℝ (fderiv ℝ periodicNSRSSkeleton.forward x).toLinearMap.range *
        (∫ a : (fderiv ℝ periodicNSRSSkeleton.forward x).toLinearMap.range,
          Real.exp (-‖a‖ ^ 2 / 2)))
    ∃ K : ℝ, 0 ≤ K ∧
      ENNReal.ofReal (∫ z in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂mu) ≤
        ENNReal.ofReal A * ENNReal.ofReal K * ENNReal.ofReal Real.pi *
          (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
            ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility.1 z)
              ∂Measure.euclideanHausdorffMeasure 0) := by
  by_cases hcell : (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).Nonempty
  · exact isolatedLabel_nonempty_fullCellLikelihood_le_sameCellIntrinsicGq
      q hnonescape hne n k hlabel hcell prior hepsilon
  · have hempty : nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = ∅ := by
      ext z
      exact ⟨fun hz => False.elim (hcell ⟨z, hz⟩), by simp⟩
    dsimp only
    refine ⟨0, le_rfl, ?_⟩
    simp [hempty]

end
end VPSP.N2PeriodicSelectedIsolatedFullCellGq20260927

#print axioms VPSP.N2PeriodicSelectedIsolatedFullCellGq20260927.isolatedLabel_nonempty_tangentGaussian_le_sameCellGq
#print axioms VPSP.N2PeriodicSelectedIsolatedFullCellGq20260927.isolatedLabel_nonempty_fullCellLikelihood_le_sameCellIntrinsicGq
#print axioms VPSP.N2PeriodicSelectedIsolatedFullCellGq20260927.isolatedLabel_fullCellLikelihood_le_sameCellIntrinsicGq
