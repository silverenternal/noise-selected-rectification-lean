import Research.NoiseSelectedRectification.N2PeriodicSheetCanonicalIncidenceCharge20260927
import Research.NoiseSelectedRectification.N2PeriodicSelectedPhysicalTailNSRSTransport20260927

/-! Full periodic canonical owner incidence splits into sheet-zero and
isolated-zero branches on the same selected cells. The isolated branch is
bounded by the literal sheet-tube complement likelihood, never by replacing
canonical cells with coefficients of the explicit atlas. -/

namespace VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927

open Set MeasureTheory Filter Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2PeriodicSelectedSheetTailGeometry20260927
open VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927
open VPSP.N2GenericCommonFrameIncidenceCharge20260927
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P1EnergyGapPosteriorTail
open VPSP.P2NSRSPromotedComplementTail

noncomputable section

/-- Same canonical boundary-owner trace, restricted to isolated zero points
in the periodic normal/tangent chart. -/
def periodicIsolatedZeroOwnerTrace
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  periodicPhysicalNormalTangent ⁻¹'
      selectedBoundaryOwnerZeroTrace periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∩
    {p | p.1 ≠ 0}

/-- The entire actual canonical boundary-owner trace in physical coordinates. -/
def periodicFullZeroOwnerTrace
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  periodicPhysicalNormalTangent ⁻¹'
    selectedBoundaryOwnerZeroTrace periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

/-- Full mixed-fibre owner incidence is exactly the union of sheet-zero
and isolated-zero incidence, without changing selected cells or indices. -/
theorem periodic_fullOwner_incidence_eq_sheet_union_isolated
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) (radius : ℝ) :
    commonFrameIncidenceTube (periodicSelectedRawSource hnonescape hne)
      (periodicFullZeroOwnerTrace hnonescape hne) N radius =
    commonFrameIncidenceTube (periodicSelectedRawSource hnonescape hne)
      (periodicSheetZeroOwnerTrace hnonescape hne) N radius ∪
    commonFrameIncidenceTube (periodicSelectedRawSource hnonescape hne)
      (periodicIsolatedZeroOwnerTrace hnonescape hne) N radius := by
  have htrace : ∀ n, periodicFullZeroOwnerTrace hnonescape hne n =
      periodicSheetZeroOwnerTrace hnonescape hne n ∪
        periodicIsolatedZeroOwnerTrace hnonescape hne n := by
    intro n
    ext p
    by_cases hp : p.1 = 0
    · simp [periodicFullZeroOwnerTrace, periodicSheetZeroOwnerTrace,
        periodicIsolatedZeroOwnerTrace, hp]
    · simp [periodicFullZeroOwnerTrace, periodicSheetZeroOwnerTrace,
        periodicIsolatedZeroOwnerTrace, hp]
  ext p
  simp only [commonFrameIncidenceTube, htrace, Metric.thickening_union,
    Set.inter_union_distrib_left, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨n, hn, h⟩
    rcases h with h | h
    · exact Or.inl ⟨n, hn, h⟩
    · exact Or.inr ⟨n, hn, h⟩
  · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
    · exact ⟨n, hn, Or.inl h⟩
    · exact ⟨n, hn, Or.inr h⟩

private theorem boundaryOwnerZeroTrace_subset_zeroFibre
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    selectedBoundaryOwnerZeroTrace periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ⊆
        periodicNSRSSkeleton.zeroFibre := by
  intro z hz
  rcases hz with (hz | hz) | hz
  · exact hz.2
  · exact hz.2
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    obtain ⟨_, hkcell⟩ := Set.mem_iUnion.mp hk
    exact hkcell.2

/-- Every off-sheet zero of the periodic residual has normal coordinate
exactly one, independently of the selected owner index. -/
theorem periodicIsolatedZeroOwnerTrace_normal_eq_one
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ periodicIsolatedZeroOwnerTrace hnonescape hne n) :
    p.1 = 1 := by
  have hzero := boundaryOwnerZeroTrace_subset_zeroFibre hnonescape hne n hp.1
  rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion] at hzero
  obtain ⟨alpha, halpha⟩ := Set.mem_iUnion.mp hzero
  cases alpha with
  | inl u =>
      have hsheet : p.1 = 0 := by
        change (planeToPair (periodicPhysicalNormalTangent p)).2 = 0 at halpha
        simpa [periodicPhysicalNormalTangent, planeToPair_pairToPlane] using halpha
      exact False.elim (hp.2 hsheet)
  | inr k =>
      change periodicPhysicalNormalTangent p =
        pairToPlane (VPSP.P1PeriodicMixedCodimensionWitness.periodicIsolatedPoint k)
        at halpha
      have hpair := congrArg planeToPair halpha
      simpa [periodicPhysicalNormalTangent, planeToPair_pairToPlane,
        VPSP.P1PeriodicMixedCodimensionWitness.periodicIsolatedPoint] using
        congrArg Prod.snd hpair

/-- A tube of radius below one half around isolated zero owners is outside
the literal periodic sheet tube. -/
theorem periodic_isolatedOwner_incidence_subset_sheetTube_compl
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) {radius : ℝ} (hradius : radius < 1 / 2) :
    affineSheetGlobalProductCoordinate ⁻¹'
      commonFrameIncidenceTube
        (periodicSelectedRawSource hnonescape hne)
        (periodicIsolatedZeroOwnerTrace hnonescape hne) N radius ⊆
      planeToPair ⁻¹' periodicSheetTubeᶜ := by
  intro z hz
  obtain ⟨n, _, hpair⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨_, hnear⟩ := hpair
  obtain ⟨p, hp, hdist⟩ := Metric.mem_thickening_iff.mp hnear
  have hpone : p.1 = 1 :=
    periodicIsolatedZeroOwnerTrace_normal_eq_one hnonescape hne n hp
  have hcoord : dist (affineSheetGlobalProductCoordinate z).1 p.1 ≤
      dist (affineSheetGlobalProductCoordinate z) p := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  rw [hpone] at hcoord
  have hnormal : 1 / 2 < (planeToPair z).2 := by
    have hlt := (hcoord.trans_lt hdist).trans hradius
    rw [Real.dist_eq] at hlt
    dsimp only [affineSheetGlobalProductCoordinate] at hlt
    have hleft := (abs_lt.mp hlt).1
    linarith
  intro hsheet
  exact (not_le_of_gt hnormal) hsheet.2.2

/-- Exact set-restricted transport for the actual periodic Gaussian prior.
It applies to arbitrary measurable physical regions, including canonical
selected cells and their incidence subsets. -/
theorem periodic_gaussianPrior_setIntegral_eq_pairDensity
    (region : Set (NSRSAmbient 2)) (hregion : MeasurableSet region)
    (epsilon : ℝ) :
    (∫ x in region,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        periodicStandardGaussianPrior) =
      standardGaussianNormalizingConstant 2 *
        ∫ p in pairToPlane ⁻¹' region,
          periodicPosteriorDensity epsilon p ∂volume := by
  let prior := standardGaussianDensityPriorCompatibility periodicNSRSSkeleton
  have hprior := prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
    region hregion epsilon
  change (∫ x in region,
    residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton
        (standardGaussianNormalizingConstant 2)) = _
  rw [hprior]
  change (∫ x in region,
    (standardGaussianNormalizingConstant 2 * periodicNSRSSkeleton.gaussianWeight x) *
      residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) = _
  calc
    (∫ x in region,
      (standardGaussianNormalizingConstant 2 * periodicNSRSSkeleton.gaussianWeight x) *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
      standardGaussianNormalizingConstant 2 *
        ∫ x in region, periodicNSRSSkeleton.gaussianWeight x *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun hregion
        intro x hx
        ring
    _ = _ := by
      rw [periodic_volumeKernel_setIntegral_pairToPlane region hregion epsilon]

/-- The entire genuine periodic Gaussian-prior likelihood outside the
literal sheet tube is `o(epsilon)`. -/
theorem periodicPlane_sheetTube_compl_likelihood_div_epsilon_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      (∫ x in planeToPair ⁻¹' periodicSheetTubeᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          periodicStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hregion : MeasurableSet (planeToPair ⁻¹' periodicSheetTubeᶜ) :=
    measurableSet_periodicSheetTube.compl.preimage continuous_planeToPair.measurable
  have hpre : pairToPlane ⁻¹' (planeToPair ⁻¹' periodicSheetTubeᶜ) =
      periodicSheetTubeᶜ := by
    ext p
    simp [planeToPair_pairToPlane]
  have hidentity : (fun epsilon : ℝ =>
      (∫ x in planeToPair ⁻¹' periodicSheetTubeᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          periodicStandardGaussianPrior) / epsilon) =
      (fun epsilon => standardGaussianNormalizingConstant 2 *
        ((∫ p in periodicSheetTubeᶜ,
          periodicPosteriorDensity epsilon p ∂volume) / epsilon)) := by
    funext epsilon
    rw [periodic_gaussianPrior_setIntegral_eq_pairDensity _ hregion epsilon, hpre]
    ring
  rw [hidentity]
  simpa using
    (periodicSheetTube_compl_mass_div_epsilon_tendsto_zero.const_mul
      (standardGaussianNormalizingConstant 2))

/-- For every canonical selected head and every fixed sufficiently thin
isolated-owner incidence tube, its *actual same-cell* Gaussian likelihood is
`o(epsilon)`. The proof bounds the physical region by the entire literal
sheet-tube complement; it does not assign explicit-atlas coefficients to
canonical cells. -/
theorem periodic_isolatedOwner_incidence_likelihood_div_epsilon_tendsto_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) {radius : ℝ} (hradius : radius < 1 / 2) :
    Tendsto (fun epsilon : ℝ =>
      (∫ z in affineSheetGlobalProductCoordinate ⁻¹'
          commonFrameIncidenceTube
            (periodicSelectedRawSource hnonescape hne)
            (periodicIsolatedZeroOwnerTrace hnonescape hne) N radius,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  let S : Set (NSRSAmbient 2) :=
    affineSheetGlobalProductCoordinate ⁻¹'
      commonFrameIncidenceTube
        (periodicSelectedRawSource hnonescape hne)
        (periodicIsolatedZeroOwnerTrace hnonescape hne) N radius
  let T : Set (NSRSAmbient 2) := planeToPair ⁻¹' periodicSheetTubeᶜ
  have hSsub : S ⊆ T :=
    periodic_isolatedOwner_incidence_subset_sheetTube_compl
      hnonescape hne N hradius
  have hU : ∀ n, MeasurableSet (periodicSelectedRawSource hnonescape hne n) := by
    intro n
    exact (isOpen_nearLevelCanonicalSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape
      (nearLevelCanonicalAllocationCenters periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)).measurableSet.preimage
          continuous_periodicPhysicalNormalTangent.measurable
  have hS : MeasurableSet S := by
    exact (VPSP.N2CurvedChartOwnerIncidenceTransfer20260927.measurableSet_commonFrameIncidenceTube
      (periodicSelectedRawSource hnonescape hne) hU
      (periodicIsolatedZeroOwnerTrace hnonescape hne) N radius).preimage
        VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.continuous_affineSheetGlobalProductCoordinate.measurable
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (∫ z in S,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) / epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact div_nonneg (integral_nonneg fun _ => Real.exp_nonneg _) hepsilon.le
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in S,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) / epsilon ≤
      (∫ z in T,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) / epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hf : Integrable
        (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
        periodicStandardGaussianPrior := by
      rw [residualGaussianLikelihood_eq_energyGapLikelihood]
      exact integrable_energyGapLikelihood _
        (measurable_residualEnergy periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility)
        (residualEnergy_nonneg periodicNSRSSkeleton) hepsilon
    have hle : (∫ z in S,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) ≤
      ∫ z in T,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior := by
      exact setIntegral_mono_set hf.integrableOn
        (ae_of_all _ fun _ => Real.exp_nonneg _)
        (ae_of_all _ hSsub)
    exact div_le_div_of_nonneg_right hle hepsilon.le
  have hlimit := periodicPlane_sheetTube_compl_likelihood_div_epsilon_tendsto_zero
  change Tendsto (fun epsilon : ℝ =>
    (∫ z in T, residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
      periodicStandardGaussianPrior) / epsilon) (𝓝[>] (0 : ℝ)) (𝓝 0) at hlimit
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hlimit hnonneg hupper

/-- At a matching physical radius below the sheet half-width, the full
canonical owner-incidence likelihood is bounded by one sheet prior charge
plus the genuine global off-sheet likelihood. -/
theorem periodic_fullOwner_incidence_likelihood_le_sheetPrior_add_offSheet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) {radius epsilon : ℝ}
    (hradius : radius < 1 / 2) (hepsilon : 0 < epsilon) :
    (∫ z in affineSheetGlobalProductCoordinate ⁻¹'
        commonFrameIncidenceTube
          (periodicSelectedRawSource hnonescape hne)
          (periodicFullZeroOwnerTrace hnonescape hne) N radius,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) ≤
      periodicStandardGaussianPrior.real
        (affineSheetGlobalProductCoordinate ⁻¹'
          commonFrameIncidenceTube
            (periodicSelectedRawSource hnonescape hne)
            (periodicSheetZeroOwnerTrace hnonescape hne) N radius) +
      ∫ z in planeToPair ⁻¹' periodicSheetTubeᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior := by
  let U := periodicSelectedRawSource hnonescape hne
  let Ssheet : Set (NSRSAmbient 2) :=
    affineSheetGlobalProductCoordinate ⁻¹'
      commonFrameIncidenceTube U (periodicSheetZeroOwnerTrace hnonescape hne) N radius
  let Siso : Set (NSRSAmbient 2) :=
    affineSheetGlobalProductCoordinate ⁻¹'
      commonFrameIncidenceTube U (periodicIsolatedZeroOwnerTrace hnonescape hne) N radius
  let T : Set (NSRSAmbient 2) := planeToPair ⁻¹' periodicSheetTubeᶜ
  have hU : ∀ n, MeasurableSet (U n) := by
    intro n
    exact (isOpen_nearLevelCanonicalSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape
      (nearLevelCanonicalAllocationCenters periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)).measurableSet.preimage
          continuous_periodicPhysicalNormalTangent.measurable
  have hSiso : MeasurableSet Siso := by
    exact (VPSP.N2CurvedChartOwnerIncidenceTransfer20260927.measurableSet_commonFrameIncidenceTube
      U hU (periodicIsolatedZeroOwnerTrace hnonescape hne) N radius).preimage
        VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.continuous_affineSheetGlobalProductCoordinate.measurable
  have hSheetSub : Ssheet ⊆ Tᶜ := by
    intro z hz
    change ¬ planeToPair z ∈ periodicSheetTubeᶜ
    exact fun hn => hn (periodic_sheetZeroOwner_incidence_subset_literalSheetTube
      hnonescape hne N hradius hz)
  have hIsoSub : Siso ⊆ T :=
    periodic_isolatedOwner_incidence_subset_sheetTube_compl
      hnonescape hne N hradius
  have hdisj : Disjoint Ssheet Siso := by
    apply Set.disjoint_left.mpr
    intro z hzsheet hziso
    exact (hSheetSub hzsheet) (hIsoSub hziso)
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable
      (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
      periodicStandardGaussianPrior := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood _
      (measurable_residualEnergy periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg periodicNSRSSkeleton) hepsilon
  have hsplit : (∫ z in affineSheetGlobalProductCoordinate ⁻¹'
      commonFrameIncidenceTube U
        (periodicFullZeroOwnerTrace hnonescape hne) N radius,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) =
      (∫ z in Ssheet,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) +
      (∫ z in Siso,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) := by
    rw [periodic_fullOwner_incidence_eq_sheet_union_isolated]
    change (∫ z in Ssheet ∪ Siso,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) = _
    exact setIntegral_union hdisj hSiso hf.integrableOn hf.integrableOn
  have hsheetBound : (∫ z in Ssheet,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
        periodicStandardGaussianPrior.real Ssheet := by
    have hone : (∫ z in Ssheet,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) ≤
          ∫ z in Ssheet, (1 : ℝ) ∂periodicStandardGaussianPrior := by
      apply setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn
        (by
          exact (VPSP.N2CurvedChartOwnerIncidenceTransfer20260927.measurableSet_commonFrameIncidenceTube
            U hU (periodicSheetZeroOwnerTrace hnonescape hne) N radius).preimage
              VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.continuous_affineSheetGlobalProductCoordinate.measurable)
      intro z hz
      exact (residualGaussianLikelihood_nonneg_le_one
        periodicNSRSSkeleton hepsilon z).2
    simpa only [integral_const, Measure.restrict_apply_univ, Measure.real,
      smul_eq_mul, mul_one] using hone
  have hisoBound : (∫ z in Siso,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      ∫ z in T,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior := by
    exact setIntegral_mono_set hf.integrableOn
      (ae_of_all _ fun _ => (residualGaussianLikelihood_nonneg_le_one
        periodicNSRSSkeleton hepsilon _).1)
      (ae_of_all _ hIsoSub)
  rw [hsplit]
  exact add_le_add hsheetBound hisoBound

/-- The complete mixed-fibre boundary-owner incidence tube of the *original
periodic canonical selected allocation* has arbitrarily small likelihood at
the matching noise radius. The sheet branch is charged once under the true
prior; the isolated branch is `o(epsilon)` by physical containment in the
literal off-sheet region. This theorem does not assume or conclude that all
low-residual points lie in this incidence tube. -/
theorem exists_eventual_periodic_fullOwner_incidence_likelihood_div_epsilon_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in affineSheetGlobalProductCoordinate ⁻¹'
          commonFrameIncidenceTube
            (periodicSelectedRawSource hnonescape hne)
            (periodicFullZeroOwnerTrace hnonescape hne) N epsilon,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior) / epsilon < eta := by
  obtain ⟨N, delta, hdelta, hsheetCharge⟩ :=
    exists_initial_periodicSheetZeroOwner_incidence_small_rankOne
      hnonescape hne (half_pos heta)
  have hdeltaEventually : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon < delta :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hdelta)
  have hhalfEventually : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon < 1 / 2 :=
    mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hcomp := periodicPlane_sheetTube_compl_likelihood_div_epsilon_tendsto_zero
  have hcompSmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in planeToPair ⁻¹' periodicSheetTubeᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) / epsilon < eta / 2 :=
    hcomp.eventually (Iio_mem_nhds (half_pos heta))
  refine ⟨N, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hdeltaEventually, hhalfEventually,
    hcompSmall] with epsilon hepsilon hεdelta hεhalf hcompε
  have hbound := periodic_fullOwner_incidence_likelihood_le_sheetPrior_add_offSheet
    hnonescape hne N hεhalf hepsilon
  have hsheetε := hsheetCharge epsilon hepsilon hεdelta
  have hdiv := div_le_div_of_nonneg_right hbound hepsilon.le
  rw [add_div] at hdiv
  have hsheetRatio : periodicStandardGaussianPrior.real
      (affineSheetGlobalProductCoordinate ⁻¹'
        commonFrameIncidenceTube
          (periodicSelectedRawSource hnonescape hne)
          (periodicSheetZeroOwnerTrace hnonescape hne) N epsilon) /
        epsilon ≤ eta / 2 := by
    exact (div_le_iff₀ hepsilon).2 hsheetε
  exact lt_of_le_of_lt hdiv (by linarith)

end
end VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927

#print axioms VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodicIsolatedZeroOwnerTrace_normal_eq_one
#print axioms VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodic_isolatedOwner_incidence_subset_sheetTube_compl
#print axioms VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodic_gaussianPrior_setIntegral_eq_pairDensity
#print axioms VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodic_isolatedOwner_incidence_likelihood_div_epsilon_tendsto_zero
#print axioms VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodic_fullOwner_incidence_eq_sheet_union_isolated
#print axioms VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.exists_eventual_periodic_fullOwner_incidence_likelihood_div_epsilon_lt
