import Research.NoiseSelectedRectification.N2CurvedChartOwnerIncidenceTransfer20260927
import Research.NoiseSelectedRectification.N2PeriodicSelectedCompactCoreSourceTube20260927
import Research.NoiseSelectedRectification.N2AffineDiskOneTimeIncidenceCharge20260927
import Research.NoiseSelectedRectification.N1AffineActualPosteriorProductFactorization20260924

/-! The actual periodic Gaussian prior in the sheet normal/tangent chart.
The source/owner geometry of the full mixed zero fibre is kept distinct. -/

namespace VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.N2GenericCommonFrameIncidenceCharge20260927
open VPSP.N2FlatBallOneTimeIncidenceCharge20260927
open VPSP.N1AffineActualPosteriorProductFactorization20260924
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.N2CurvedChartOwnerIncidenceTransfer20260927
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation

noncomputable section

abbrev periodicStandardGaussianPrior : Measure (NSRSAmbient 2) :=
  gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)

/-- The nonlinear periodic residual changes the likelihood, not its ambient
standard Gaussian prior. -/
theorem periodicStandardGaussianPrior_eq_affinePrior :
    periodicStandardGaussianPrior = affineSheetStandardGaussianPrior := by
  rfl

/-- Exact pushforward of the actual periodic prior into the global sheet
normal/tangent chart; the Jacobian and multiplicity constant are both one. -/
theorem map_periodicStandardGaussianPrior_sheetChart :
    Measure.map affineSheetGlobalProductCoordinate
      periodicStandardGaussianPrior =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [periodicStandardGaussianPrior_eq_affinePrior]
  exact map_affineSheetGlobalProductCoordinate_standardGaussianPrior

/-- The physical periodic normal/tangent map is the inverse of this chart. -/
theorem periodicPhysicalNormalTangent_sheetChart (z : NSRSAmbient 2) :
    periodicPhysicalNormalTangent (affineSheetGlobalProductCoordinate z) = z := by
  simp [periodicPhysicalNormalTangent, affineSheetGlobalProductCoordinate,
    pairToPlane_planeToPair]

/-- No new allocation is created: source disjointification in the sheet
chart pulls back exactly to the original canonical selected ambient cell. -/
theorem periodic_sheetChart_disjointifiedRawSource_eq_selectedCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affineSheetGlobalProductCoordinate ⁻¹'
      disjointifyCover (periodicSelectedRawSource hnonescape hne) n =
      nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  ext z
  simp only [Set.mem_preimage, periodicSelectedRawSource, disjointifyCover,
    nearLevelCanonicalAllocatedCell, Set.mem_sdiff, Set.mem_iUnion]
  rw [periodicPhysicalNormalTangent_sheetChart]

/-- Only the sheet-zero portion of the actual boundary-owner trace belongs
to the common rank-one zero section. Isolated-root zeroes are excluded. -/
def periodicSheetZeroOwnerTrace
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  periodicPhysicalNormalTangent ⁻¹'
      selectedBoundaryOwnerZeroTrace periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∩
    {p | p.1 = 0}

/-- For radius below the literal half-width, this incidence preimage lies
inside the original nonlinear periodic sheet tube. -/
theorem periodic_sheetZeroOwner_incidence_subset_literalSheetTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) {radius : ℝ} (hradius : radius < 1 / 2) :
    affineSheetGlobalProductCoordinate ⁻¹'
      commonFrameIncidenceTube
        (periodicSelectedRawSource hnonescape hne)
        (periodicSheetZeroOwnerTrace hnonescape hne) N radius ⊆
      planeToPair ⁻¹' periodicSheetTube := by
  intro z hz
  obtain ⟨n, _, hpair⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨_, hnear⟩ := hpair
  obtain ⟨p, hp, hdist⟩ := Metric.mem_thickening_iff.mp hnear
  have hpzero : p.1 = 0 := hp.2
  have hcoord : dist (affineSheetGlobalProductCoordinate z).1 p.1 ≤
      dist (affineSheetGlobalProductCoordinate z) p := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  rw [hpzero] at hcoord
  have habs : |(planeToPair z).2| < 1 / 2 := by
    have hlt := (hcoord.trans_lt hdist).trans hradius
    simpa [affineSheetGlobalProductCoordinate, Real.dist_eq] using hlt
  change planeToPair z ∈ periodicSheetTube
  exact ⟨Set.mem_univ _, (abs_le.mp habs.le)⟩

/-- The actual periodic canonical selected cells have an arbitrarily small
one-time Gaussian prior charge near their *sheet-zero* owner incidence.
This does not charge the separate isolated-root zero incidence. -/
theorem exists_initial_periodicSheetZeroOwner_incidence_small_rankOne
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
      ∀ radius : ℝ, 0 < radius → radius < delta →
        periodicStandardGaussianPrior.real
          (affineSheetGlobalProductCoordinate ⁻¹'
            commonFrameIncidenceTube
              (periodicSelectedRawSource hnonescape hne)
              (periodicSheetZeroOwnerTrace hnonescape hne) N radius) ≤
          eta * radius := by
  let U := periodicSelectedRawSource hnonescape hne
  let Z := periodicSheetZeroOwnerTrace hnonescape hne
  have hopen : ∀ n, IsOpen (U n) := by
    intro n
    exact (isOpen_nearLevelCanonicalSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape
      (nearLevelCanonicalAllocationCenters periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)).preimage
        continuous_periodicPhysicalNormalTangent
  have hzero : ∀ n p, p ∈ Z n → p.1 = (0 : ℝ) := by
    intro n p hp
    exact hp.2
  have hcover : ∀ s : ℝ, ((0 : ℝ), s) ∈ ⋃ n, U n := by
    intro s
    obtain ⟨head, delta, hdelta, hhead⟩ :=
      exists_finite_periodic_source_head_uniform_normal_tube
        hnonescape hne ({s} : Set ℝ) isCompact_singleton
    have hx : ((0 : ℝ), s) ∈ Metric.ball (0 : ℝ) delta ×ˢ ({s} : Set ℝ) :=
      ⟨Metric.mem_ball_self hdelta, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hhead hx)
    obtain ⟨_, hnU⟩ := Set.mem_iUnion.mp hn
    exact Set.mem_iUnion.mpr ⟨n, hnU⟩
  let M := gaussianPDFReal 0 1 0
  have hM : 0 ≤ M := gaussianPDFReal_nonneg 0 1 0
  have hnormal : ∀ radius : ℝ, 0 < radius →
      (gaussianReal 0 1) (Metric.ball (0 : ℝ) radius) ≤
        ENNReal.ofReal ((2 * M) * radius ^ (1 : ℕ)) := by
    intro radius hradius
    have h := standardGaussian_normalBall_le_four_pdf0_t
      (show 0 < radius / 2 by linarith)
    have hball : Metric.ball (0 : ℝ) (2 * (radius / 2)) =
        Metric.ball (0 : ℝ) radius := by congr 1; ring
    rw [hball] at h
    convert h using 1
    congr 1
    simp only [pow_one]
    ring
  have htight : ∀ theta : ℝ, 0 < theta →
      ∃ K : Set ℝ, IsCompact K ∧ (gaussianReal 0 1).real Kᶜ ≤ theta := by
    intro theta htheta
    have hsmall : 0 < ENNReal.ofReal theta := ENNReal.ofReal_pos.mpr htheta
    obtain ⟨K, hK, hKmass⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := gaussianReal 0 1))
        (ENNReal.ofReal theta) hsmall
    refine ⟨K, hK, ?_⟩
    have hmass : (gaussianReal 0 1) Kᶜ ≤ ENNReal.ofReal theta := by
      simpa using hKmass (gaussianReal 0 1) rfl
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    simpa [Measure.real, ENNReal.toReal_ofReal htheta.le] using hreal
  have hdom : Measure.map affineSheetGlobalProductCoordinate
      periodicStandardGaussianPrior ≤
      ENNReal.ofReal (1 : ℝ) •
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [map_periodicStandardGaussianPrior_sheetChart]
    simp
  have hcharge := exists_initial_curvedChart_incidencePreimage_small_power_charge
    periodicStandardGaussianPrior affineSheetGlobalProductCoordinate
    continuous_affineSheetGlobalProductCoordinate.measurable
    U hopen Z 0 hzero hcover
    (gaussianReal 0 1) (gaussianReal 0 1)
    1 (2 * M) (by positivity) hnormal htight
    1 (by norm_num) hdom heta
  simpa only [U, Z, pow_one] using hcharge

/-- The full periodic canonical boundary-owner trace cannot be treated as
lying on the sheet zero section: it owns an isolated zero at normal height
one. This is a geometric obstruction to applying the sheet charge unchanged
to the complete mixed-codimension zero fibre. -/
theorem exists_periodic_fullBoundaryOwnerTrace_off_sheet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ n : ℕ, ∃ z : NSRSAmbient 2,
      z ∈ selectedBoundaryOwnerZeroTrace periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∧
      (affineSheetGlobalProductCoordinate z).1 = 1 := by
  let z : NSRSAmbient 2 := pairToPlane (0, 1)
  have hz : z ∈ periodicNSRSSkeleton.zeroFibre := by
    rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion]
    refine Set.mem_iUnion.mpr ⟨Sum.inr (0 : ℤ), ?_⟩
    change z = pairToPlane (VPSP.P1PeriodicMixedCodimensionWitness.periodicIsolatedPoint 0)
    simp [z, VPSP.P1PeriodicMixedCodimensionWitness.periodicIsolatedPoint]
  have hregion := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hregion
  refine ⟨n, z, Or.inl (Or.inl ⟨hn, hz⟩), ?_⟩
  simp [z, affineSheetGlobalProductCoordinate, planeToPair_pairToPlane]

end
end VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927

#print axioms VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927.map_periodicStandardGaussianPrior_sheetChart
#print axioms VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927.periodic_sheetChart_disjointifiedRawSource_eq_selectedCell
#print axioms VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927.periodic_sheetZeroOwner_incidence_subset_literalSheetTube
#print axioms VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927.exists_initial_periodicSheetZeroOwner_incidence_small_rankOne
#print axioms VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927.exists_periodic_fullBoundaryOwnerTrace_off_sheet
