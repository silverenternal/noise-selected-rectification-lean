import Research.NoiseSelectedRectification.N2PeriodicSheetCanonicalIncidenceCharge20260927

/-! Exact discrete geometry of the isolated-owner incidence for the original
periodic canonical selected allocation. -/
namespace VPSP.N2PeriodicIsolatedCanonicalGridGeometry20260927

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.N2GenericCommonFrameIncidenceCharge20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2CurvedChartOwnerIncidenceTransfer20260927
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.P1PeriodicMixedCodimensionWitness

noncomputable section

/-- The isolated part of the literal canonical boundary-owner zero trace. -/
def periodicGridOwnerTrace
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  periodicPhysicalNormalTangent ⁻¹'
      selectedBoundaryOwnerZeroTrace periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∩
    {p | p.1 ≠ 0}

/-- Every isolated owner is a literal integer-grid zero in the physical
normal/tangent chart. The assertion concerns owner traces of actual cells. -/
theorem periodicGridOwnerTrace_eq_integer_grid
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ periodicGridOwnerTrace hnonescape hne n) :
    ∃ k : ℤ, p = (1, (k : ℝ)) := by
  have hzero : periodicPhysicalNormalTangent p ∈
      periodicNSRSSkeleton.zeroFibre := by
    rcases hp.1 with (hz | hz) | hz
    · exact hz.2
    · exact hz.2
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
      obtain ⟨_, hkcell⟩ := Set.mem_iUnion.mp hk
      exact hkcell.2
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
        pairToPlane (periodicIsolatedPoint k) at halpha
      have hpair := congrArg planeToPair halpha
      have hcoords : (p.2, p.1) = ((k : ℝ), 1) := by
        simpa [periodicPhysicalNormalTangent, planeToPair_pairToPlane,
          periodicIsolatedPoint] using hpair
      refine ⟨k, ?_⟩
      exact Prod.ext (congrArg Prod.snd hcoords) (congrArg Prod.fst hcoords)

/-- A one-time envelope of the actual isolated selected incidence. Both
coordinates must be close to the same isolated integer-grid root. -/
theorem periodic_isolatedOwner_incidence_subset_gridTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) (radius : ℝ) :
    commonFrameIncidenceTube
        (periodicSelectedRawSource hnonescape hne)
        (periodicGridOwnerTrace hnonescape hne) N radius ⊆
      Metric.ball (1 : ℝ) radius ×ˢ
        (⋃ k : ℤ, Metric.ball (k : ℝ) radius) := by
  intro p hp
  obtain ⟨n, _, hpair⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨_, hnear⟩ := hpair
  obtain ⟨q, hq, hdist⟩ := Metric.mem_thickening_iff.mp hnear
  obtain ⟨k, hk⟩ := periodicGridOwnerTrace_eq_integer_grid
    hnonescape hne n hq
  subst q
  have hfirst : dist p.1 (1 : ℝ) ≤ dist p (1, (k : ℝ)) := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hsecond : dist p.2 (k : ℝ) ≤ dist p (1, (k : ℝ)) := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  exact ⟨hfirst.trans_lt hdist,
    Set.mem_iUnion.mpr ⟨k, hsecond.trans_lt hdist⟩⟩

/-- The incidence set in the grid envelope still uses precisely the
original canonical disjointified source, index by index. -/
theorem periodic_isolated_gridTube_uses_actual_selected_cell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affineSheetGlobalProductCoordinate ⁻¹'
      disjointifyCover (periodicSelectedRawSource hnonescape hne) n =
      nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n :=
  periodic_sheetChart_disjointifiedRawSource_eq_selectedCell hnonescape hne n

/-- The precise analytic interface for rank-two physical prior charging of
the *actual* isolated-owner incidence. The lattice small-ball estimate is a
separate obligation; no explicit atlas cells appear. -/
theorem periodic_isolatedOwner_incidence_rankTwo_of_lattice_bound
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) (radius : ℝ) (hradius : 0 < radius)
    (Dn Dt : ℝ) (hDn : 0 ≤ Dn) (hDt : 0 ≤ Dt)
    (hnormal : (gaussianReal 0 1) (Metric.ball (1 : ℝ) radius) ≤
      ENNReal.ofReal (Dn * radius))
    (hlattice : (gaussianReal 0 1)
      (⋃ k : ℤ, Metric.ball (k : ℝ) radius) ≤
        ENNReal.ofReal (Dt * radius)) :
    periodicStandardGaussianPrior.real
      (affineSheetGlobalProductCoordinate ⁻¹'
        commonFrameIncidenceTube
          (periodicSelectedRawSource hnonescape hne)
          (periodicGridOwnerTrace hnonescape hne) N radius) ≤
      (Dn * Dt) * radius ^ 2 := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  let E : Set (ℝ × ℝ) := Metric.ball (1 : ℝ) radius ×ˢ
    (⋃ k : ℤ, Metric.ball (k : ℝ) radius)
  have hsubset : affineSheetGlobalProductCoordinate ⁻¹'
      commonFrameIncidenceTube
        (periodicSelectedRawSource hnonescape hne)
        (periodicGridOwnerTrace hnonescape hne) N radius ⊆
      affineSheetGlobalProductCoordinate ⁻¹' E :=
    Set.preimage_mono (periodic_isolatedOwner_incidence_subset_gridTube
      hnonescape hne N radius)
  have hE : MeasurableSet E :=
    (Metric.isOpen_ball.measurableSet).prod
      (MeasurableSet.iUnion fun k => Metric.isOpen_ball.measurableSet)
  have hdom : Measure.map affineSheetGlobalProductCoordinate
      periodicStandardGaussianPrior ≤
      ENNReal.ofReal (1 : ℝ) •
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [map_periodicStandardGaussianPrior_sheetChart]
    simp
  have htransfer := chart_preimage_measureReal_le_product
    periodicStandardGaussianPrior (gaussianReal 0 1) (gaussianReal 0 1)
    affineSheetGlobalProductCoordinate
    continuous_affineSheetGlobalProductCoordinate.measurable
    1 (by norm_num) hdom E hE
  have hprod : ((gaussianReal 0 1).prod (gaussianReal 0 1)) E ≤
      ENNReal.ofReal (Dn * radius) * ENNReal.ofReal (Dt * radius) := by
    rw [show E = Metric.ball (1 : ℝ) radius ×ˢ
      (⋃ k : ℤ, Metric.ball (k : ℝ) radius) by rfl,
      Measure.prod_prod]
    exact mul_le_mul hnormal hlattice (by positivity) (by positivity)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    hprod
  have hnonnegN : 0 ≤ Dn * radius := mul_nonneg hDn hradius.le
  have hnonnegT : 0 ≤ Dt * radius := mul_nonneg hDt hradius.le
  have hreal' : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real E ≤
      (Dn * radius) * (Dt * radius) := by
    simpa only [Measure.real, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hnonnegN,
      ENNReal.toReal_ofReal hnonnegT] using hreal
  calc
    periodicStandardGaussianPrior.real
        (affineSheetGlobalProductCoordinate ⁻¹'
          commonFrameIncidenceTube
            (periodicSelectedRawSource hnonescape hne)
            (periodicGridOwnerTrace hnonescape hne) N radius) ≤
      periodicStandardGaussianPrior.real
        (affineSheetGlobalProductCoordinate ⁻¹' E) := measureReal_mono hsubset
    _ ≤ 1 * ((gaussianReal 0 1).prod (gaussianReal 0 1)).real E := htransfer
    _ ≤ (Dn * radius) * (Dt * radius) := by simpa using hreal'
    _ = (Dn * Dt) * radius ^ 2 := by ring

end
end VPSP.N2PeriodicIsolatedCanonicalGridGeometry20260927

#print axioms VPSP.N2PeriodicIsolatedCanonicalGridGeometry20260927.periodicGridOwnerTrace_eq_integer_grid
#print axioms VPSP.N2PeriodicIsolatedCanonicalGridGeometry20260927.periodic_isolatedOwner_incidence_subset_gridTube
#print axioms VPSP.N2PeriodicIsolatedCanonicalGridGeometry20260927.periodic_isolated_gridTube_uses_actual_selected_cell

#print axioms VPSP.N2PeriodicIsolatedCanonicalGridGeometry20260927.periodic_isolatedOwner_incidence_rankTwo_of_lattice_bound
