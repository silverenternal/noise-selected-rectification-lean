import Research.NoiseSelectedRectification.N2PeriodicCanonicalBallProjection20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalMixedOwnerCharge20260927

/-! A second proof of the original periodic canonical selected likelihood
tail, now through matching-scale owner incidence plus the literal off-sheet
suppression.  This keeps the original selected cells throughout. -/

namespace VPSP.N2PeriodicCanonicalBallTailConsumer20260927

open Set MeasureTheory Filter Topology ProbabilityTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2GenericCommonFrameIncidenceCharge20260927
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2PeriodicCanonicalMixedOwnerCharge20260927
open VPSP.N2PeriodicCanonicalBallProjection20260927
open VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P1EnergyGapComplement
open VPSP.P1EnergyGapPosteriorTail

noncomputable section

private def periodicSelectedSheetTail
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (N : ℕ) :
    Set (NSRSAmbient 2) :=
  allocatedTail (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N ∩
      planeToPair ⁻¹' periodicSheetTube

/-- A head-dependent cutoff and arbitrary rank-one coefficient for the
actual selected tail restricted to the physical sheet tube.  The proof uses
the derived 4t incidence localization and the same original Gaussian prior. -/
theorem exists_initial_periodic_selectedSheetTail_sublevel_small_rankOne
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {theta : ℝ} (htheta : 0 < theta) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
      ∀ t : ℝ, 0 < t → t ≤ delta / 2 →
        periodicStandardGaussianPrior.real
          (periodicSelectedSheetTail hnonescape hne N ∩
            {z | ‖periodicNSRSSkeleton.residual z‖ ≤ t}) ≤ theta * t := by
  obtain ⟨N, delta0, hdelta0, hcharge⟩ :=
    exists_initial_periodic_mixedOwner_incidence_small_rankOne
      hnonescape hne (show 0 < theta / 4 by positivity)
  refine ⟨N, delta0 / 4, by positivity, ?_⟩
  intro t ht htdelta
  have h4t : 0 < 4 * t := by positivity
  have hsmall : 4 * t < delta0 := by
    have : 4 * t ≤ delta0 / 2 := by
      calc
        4 * t ≤ 4 * ((delta0 / 4) / 2) :=
          mul_le_mul_of_nonneg_left htdelta (by norm_num)
        _ = delta0 / 2 := by ring
    linarith
  have htrace : periodicMixedChartOwnerTrace hnonescape hne =
      periodicFullZeroOwnerTrace hnonescape hne := by
    funext n
    exact periodicMixedChartOwnerTrace_eq_fullOwnerTrace hnonescape hne n
  have hsubset : periodicSelectedSheetTail hnonescape hne N ∩
      {z | ‖periodicNSRSSkeleton.residual z‖ ≤ t} ⊆
      affineSheetGlobalProductCoordinate ⁻¹'
        commonFrameIncidenceTube
          (periodicSelectedRawSource hnonescape hne)
          (periodicMixedChartOwnerTrace hnonescape hne) N (4 * t) := by
    intro z hz
    let p := affineSheetGlobalProductCoordinate z
    have hpCell : p ∈ ⋃ n ≥ N,
        disjointifyCover (periodicSelectedRawSource hnonescape hne) n := by
      obtain ⟨n, hn, hcell⟩ := Set.mem_iUnion₂.mp hz.1.1
      have hchart : p ∈ disjointifyCover
          (periodicSelectedRawSource hnonescape hne) n := by
        rw [← periodic_sheetChart_disjointifiedRawSource_eq_selectedCell
          hnonescape hne n] at hcell
        exact hcell
      exact Set.mem_iUnion₂.mpr ⟨n, hn, hchart⟩
    have hpRes : ‖periodicNSRSSkeleton.residual
        (periodicPhysicalNormalTangent p)‖ ≤ t := by
      rw [periodicPhysicalNormalTangent_sheetChart]
      exact hz.2
    have hpSheet : |p.1| ≤ 1 / 2 := by
      have hsheet : planeToPair z ∈ periodicSheetTube := hz.1.2
      change planeToPair z ∈ Set.univ ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) at hsheet
      simpa [p, affineSheetGlobalProductCoordinate, abs_le] using hsheet.2
    have hloc := periodic_selectedTail_sublevel_subset_ownerIncidence_union_offSheet
      hnonescape hne N ht ⟨hpCell, hpRes⟩
    rcases hloc with hloc | hoff
    · rw [htrace]
      exact hloc
    · exact False.elim (not_lt_of_ge hpSheet hoff)
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hbound := (measureReal_mono hsubset).trans
    (hcharge (4 * t) h4t hsmall)
  calc
    periodicStandardGaussianPrior.real
        (periodicSelectedSheetTail hnonescape hne N ∩
          {z | ‖periodicNSRSSkeleton.residual z‖ ≤ t}) ≤
      theta / 4 * (4 * t) := hbound
    _ = theta * t := by ring

/-- The periodic sheet-restricted selected tail is uniformly negligible at
rank-one scale by the Gaussian shell lemma applied to the proved sublevel
charge. This is an independent incidence-based route. -/
theorem exists_eventual_periodic_selectedSheetTail_likelihood_div_epsilon_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in periodicSelectedSheetTail hnonescape hne N,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) / epsilon < eta := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  let rho : NSRSAmbient 2 → ℝ :=
    fun z => ‖periodicNSRSSkeleton.residual z‖
  have hrho : Measurable rho := by
    unfold rho NSRSFibreSkeleton.residual
    exact ((periodicNSRSSkeleton_hasCleanStratumCompatibility.1.continuous.sub
      continuous_const).norm).measurable
  have hS : ∀ N, MeasurableSet (periodicSelectedSheetTail hnonescape hne N) := by
    intro N
    unfold periodicSelectedSheetTail
    exact (measurableSet_allocatedTail _
      (measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N).inter
      (measurableSet_periodicSheetTube.preimage continuous_planeToPair.measurable)
  have hvolume : ∀ theta : ℝ, 0 < theta →
      ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
        ∀ t : ℝ, 0 < t → t ≤ delta / 2 →
          periodicStandardGaussianPrior.real
            (periodicSelectedSheetTail hnonescape hne N ∩
              {z | rho z ≤ t}) ≤ theta * t ^ (1 : ℕ) := by
    intro theta htheta
    obtain ⟨N, delta, hdelta, hbound⟩ :=
      exists_initial_periodic_selectedSheetTail_sublevel_small_rankOne
        hnonescape hne htheta
    exact ⟨N, delta, hdelta, fun t ht htdelta => by
      simpa [rho] using hbound t ht htdelta⟩
  have htail := exists_eventual_gaussianTail_of_twoScaleVolumeCharge
    periodicStandardGaussianPrior rho hrho (fun _ => norm_nonneg _)
    (periodicSelectedSheetTail hnonescape hne) hS 1 hvolume heta
  simpa only [rho, VPSP.P2SublevelEvidencePowerLaw.gaussianLikelihood,
    residualGaussianLikelihood, pow_one] using htail

/-- Conditional on the actual canonical near-level nonescape certificate,
the full original selected tail is negligible at rank-one scale. This proof
uses the new matching-scale same-index incidence estimate on the sheet and
the independently proved physical off-sheet suppression. -/
theorem exists_eventual_periodic_selectedTail_via_ownerIncidence_div_epsilon_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in allocatedTail
          (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) / epsilon < eta := by
  obtain ⟨N, hsheet⟩ :=
    exists_eventual_periodic_selectedSheetTail_likelihood_div_epsilon_lt
      hnonescape hne (show 0 < eta / 2 by positivity)
  have hoff : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in planeToPair ⁻¹' periodicSheetTubeᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) / epsilon < eta / 2 :=
    periodicPlane_sheetTube_compl_likelihood_div_epsilon_tendsto_zero.eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < eta / 2))
  refine ⟨N, ?_⟩
  filter_upwards [hsheet, hoff, self_mem_nhdsWithin] with
    epsilon hsheetE hoffE hepsilon
  let T := allocatedTail
    (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N
  let P := planeToPair ⁻¹' periodicSheetTube
  let f := residualGaussianLikelihood periodicNSRSSkeleton epsilon
  let mu := periodicStandardGaussianPrior
  have hP : MeasurableSet P :=
    measurableSet_periodicSheetTube.preimage continuous_planeToPair.measurable
  letI : IsProbabilityMeasure mu :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable f mu := by
    change Integrable (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
      periodicStandardGaussianPrior
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood _
      (measurable_residualEnergy periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg periodicNSRSSkeleton) hepsilon
  have hsplit : (∫ z in T ∩ P, f z ∂mu) +
      (∫ z in T \ P, f z ∂mu) = ∫ z in T, f z ∂mu :=
    integral_inter_add_sdiff hP hf.integrableOn
  have houtside : (∫ z in T \ P, f z ∂mu) ≤
      ∫ z in Pᶜ, f z ∂mu := by
    apply setIntegral_mono_set hf.integrableOn
    · exact Filter.Eventually.of_forall fun _ => Real.exp_nonneg _
    · exact Filter.Eventually.of_forall fun _ hz => hz.2
  have houtsideDiv := div_le_div_of_nonneg_right houtside hepsilon.le
  have hsheetIdent : T ∩ P = periodicSelectedSheetTail hnonescape hne N := rfl
  calc
    (∫ z in T, f z ∂mu) / epsilon =
        ((∫ z in T ∩ P, f z ∂mu) +
          (∫ z in T \ P, f z ∂mu)) / epsilon := by rw [hsplit]
    _ = (∫ z in T ∩ P, f z ∂mu) / epsilon +
        (∫ z in T \ P, f z ∂mu) / epsilon := add_div _ _ _
    _ < eta := by
      rw [hsheetIdent] at *
      have hPcompl : Pᶜ = planeToPair ⁻¹' periodicSheetTubeᶜ := by rfl
      rw [hPcompl] at houtsideDiv
      linarith

end
end VPSP.N2PeriodicCanonicalBallTailConsumer20260927

#print axioms VPSP.N2PeriodicCanonicalBallTailConsumer20260927.exists_initial_periodic_selectedSheetTail_sublevel_small_rankOne
#print axioms VPSP.N2PeriodicCanonicalBallTailConsumer20260927.exists_eventual_periodic_selectedSheetTail_likelihood_div_epsilon_lt
#print axioms VPSP.N2PeriodicCanonicalBallTailConsumer20260927.exists_eventual_periodic_selectedTail_via_ownerIncidence_div_epsilon_lt
