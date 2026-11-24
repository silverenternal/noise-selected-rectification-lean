import Research.NoiseSelectedRectification.N3PeriodicMassConservationHead20260927
import Research.NoiseSelectedRectification.P2N3LiteralPosteriorHeadTail20260926

/-! Uniform bounded-Lipschitz finite-head control from scalar coefficient
conservation, independently of the direct selected physical-tail bound. -/

namespace VPSP.N3PeriodicMassConservationBLHead20260927

open Set Filter Topology MeasureTheory
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSFiniteHeadRankSuppression
open VPSP.P2NSRSFiniteHeadPosteriorSuppression
open VPSP.P2N3LiteralPosteriorHeadTail20260926
open VPSP.P2BoundedLipschitzWeakTopology
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N3PeriodicMassConservationHead20260927
open VPSP.N3PeriodicActualSelectedCellLikelihoodLimit20260927
open VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927

noncomputable section

/-- Exact scalar identity: the full evidence minus the selected finite head
is the likelihood of its literal physical complement. -/
theorem periodic_fullEvidence_sub_selectedHead_eq_complement
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton
        (standardGaussianNormalizingConstant 2)) -
      ∑ n ∈ Finset.range N,
        ∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
            gaussianDensityPrior periodicNSRSSkeleton
              (standardGaussianNormalizingConstant 2) =
      ∫ x in (headRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
            (Finset.range N))ᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          gaussianDensityPrior periodicNSRSSkeleton
            (standardGaussianNormalizingConstant 2) := by
  let μ := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  let f := residualGaussianLikelihood periodicNSRSSkeleton epsilon
  let C := nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  let H := headRegion periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne (Finset.range N)
  letI : IsProbabilityMeasure μ :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable f μ := by
    change Integrable (residualGaussianLikelihood periodicNSRSSkeleton epsilon) μ
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood μ
      (measurable_residualEnergy periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg periodicNSRSSkeleton) hepsilon
  have hC : ∀ n, MeasurableSet (C n) :=
    measurableSet_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne
  have hH : MeasurableSet H :=
    (Finset.range N).measurableSet_biUnion (fun n _ => hC n)
  have hhead : (∫ x in H, f x ∂μ) =
      ∑ n ∈ Finset.range N, ∫ x in C n, f x ∂μ := by
    change (∫ x in ⋃ n ∈ Finset.range N, C n, f x ∂μ) = _
    exact integral_biUnion_finset (Finset.range N) (fun n _ => hC n)
      (fun i _ j _ hij => pairwiseDisjoint_nearLevelCanonicalAllocatedCell
        periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hij)
      (fun n _ => hf.integrableOn)
  have hsplit := (integral_add_compl hH hf).symm
  change (∫ x : Plane, f x ∂μ) =
    (∫ x in H, f x ∂μ) + ∫ x in Hᶜ, f x ∂μ at hsplit
  change (∫ x : Plane, f x ∂μ) -
      ∑ n ∈ Finset.range N, ∫ x in C n, f x ∂μ =
      ∫ x in Hᶜ, f x ∂μ
  rw [← hhead]
  linarith

/-- Scalar coefficient conservation gives one original selected head that
works simultaneously for every unit bounded-Lipschitz posterior test. This
proof does not invoke the separately proved selected physical-tail bound. -/
theorem exists_eventual_periodic_selectedHead_uniformBL_error_lt_via_conservation
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ test : Plane → ℝ, IsUnitBoundedLipschitz test →
        dist (∫ x, test x ∂residualPosteriorMeasure periodicNSRSSkeleton
          (gaussianDensityPrior periodicNSRSSkeleton
            (standardGaussianNormalizingConstant 2)) epsilon)
          (∑ n ∈ Finset.range N,
            ∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
                periodicNSRSSkeleton_hasCleanStratumCompatibility
                periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
              test x ∂residualPosteriorMeasure periodicNSRSSkeleton
                (gaussianDensityPrior periodicNSRSSkeleton
                  (standardGaussianNormalizingConstant 2)) epsilon) < η := by
  let μ := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  letI : IsProbabilityMeasure μ :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  let L := standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume
  have hL : 0 < L := mul_pos (standardGaussianNormalizingConstant_pos 2)
    periodicSheetRescaledLimitDensity_integral_pos
  have hδ : 0 < η * L / 4 := by positivity
  obtain ⟨N, hhead⟩ :=
    exists_eventual_periodic_fullEvidence_finiteSelectedHead_error_lt
      hnonescape hne hδ
  have hfull : Tendsto (fun epsilon : ℝ =>
      (∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ) /
        epsilon) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    convert periodic_full_gaussianPrior_evidence_div_epsilon_tendsto using 1
    ext epsilon
    ring
  have hfloor : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      L / 2 < (∫ x : Plane,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ) / epsilon := by
    have hclose := (Metric.tendsto_nhds.mp hfull) (L / 2) (by linarith)
    filter_upwards [hclose] with epsilon heps
    rw [Real.dist_eq] at heps
    linarith [(abs_lt.mp heps).1]
  refine ⟨N, ?_⟩
  filter_upwards [hhead, hfloor, self_mem_nhdsWithin] with epsilon herror hfloorε hepsilon
  let H := headRegion periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne (Finset.range N)
  let rawFull := ∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ
  let rawComp := ∫ x in Hᶜ, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ
  have hsplit := periodic_fullEvidence_sub_selectedHead_eq_complement
    hnonescape hne N hepsilon
  have hcompnorm : rawFull / epsilon -
      ∑ n ∈ Finset.range N,
        (∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ) / epsilon =
      rawComp / epsilon := by
    rw [← Finset.sum_div, ← sub_div]
    exact congrArg (fun t : ℝ => t / epsilon) hsplit
  have hcompnonneg : 0 ≤ rawComp / epsilon :=
    div_nonneg (integral_nonneg fun _ => Real.exp_nonneg _) hepsilon.le
  have hcompSmall : rawComp / epsilon < η * L / 4 := by
    change dist (rawFull / epsilon)
      (∑ n ∈ Finset.range N,
        (∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ) / epsilon) <
      η * L / 4 at herror
    rw [Real.dist_eq, hcompnorm, abs_of_nonneg hcompnonneg] at herror
    exact herror
  have hfloorPos : 0 < rawFull / epsilon := by
    change L / 2 < rawFull / epsilon at hfloorε
    linarith
  have hratio : rawComp / rawFull < η := by
    have hmul : η * (L / 2) < η * (rawFull / epsilon) :=
      mul_lt_mul_of_pos_left hfloorε hη
    have hnorm : (rawComp / epsilon) / (rawFull / epsilon) < η := by
      apply (div_lt_iff₀ hfloorPos).2
      linarith
    calc
      rawComp / rawFull = (rawComp / epsilon) / (rawFull / epsilon) := by
        exact (div_div_div_cancel_right₀ hepsilon.ne' _ _).symm
      _ < η := hnorm
  intro test htest
  have hdist := dist_literalPosterior_head_le_normalized_complement_numerator
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne μ
    (Finset.range N) test htest hepsilon
  change dist _ _ ≤ rawComp / rawFull at hdist
  exact hdist.trans_lt hratio

end
end VPSP.N3PeriodicMassConservationBLHead20260927

#print axioms VPSP.N3PeriodicMassConservationBLHead20260927.periodic_fullEvidence_sub_selectedHead_eq_complement
#print axioms VPSP.N3PeriodicMassConservationBLHead20260927.exists_eventual_periodic_selectedHead_uniformBL_error_lt_via_conservation
