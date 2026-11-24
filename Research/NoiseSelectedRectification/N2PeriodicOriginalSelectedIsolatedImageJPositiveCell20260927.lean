import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedImageJLikelihoodBridge20260927
import Research.NoiseSelectedRectification.G2_2LocalIntrinsicGqDensityFloor20260923
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927

/-! A positive original isolated owner cell forces a fixed positive unweighted
image charge. The allocation construction currently supplies a Borel cover,
but no positive-mass theorem for an isolated disjointified cell. -/

namespace VPSP.N2PeriodicOriginalSelectedIsolatedImageJPositiveCell20260927

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPeriodicNormalGram
open VPSP.N2PeriodicOriginalSelectedMixedChargeBridge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927
open VPSP.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923

noncomputable section

private theorem gaussianPrior_openPos :
    (periodicStandardGaussianPrior).IsOpenPosMeasure := by
  have hac : (volume : Measure Plane) ≪ periodicStandardGaussianPrior := by
    change (volume : Measure Plane) ≪
      (volume : Measure Plane).withDensity (fun z => ENNReal.ofReal
        (standardGaussianNormalizingConstant 2 * periodicNSRSSkeleton.gaussianWeight z))
    apply MeasureTheory.withDensity_absolutelyContinuous'
    · exact ((measurable_const.mul
        (measurable_gaussianWeight periodicNSRSSkeleton)).ennreal_ofReal).aemeasurable
    · filter_upwards with z
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      exact mul_pos (standardGaussianNormalizingConstant_pos 2)
        (by unfold NSRSFibreSkeleton.gaussianWeight; exact Real.exp_pos _)
  exact hac.isOpenPosMeasure

/-- All points above the isolated-root height in the actual selected
near-level cover receive an isolated owner label. -/
theorem above_sheet_selected_is_isolated
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {z : Plane} (hz : z ∈ residualNearLevelSet periodicNSRSSkeleton
      (Classical.choose hnonescape)) (hy : 1 < (planeToPair z).2) :
    z ∈ originalSelectedIsolatedLabelUnion hnonescape hne := by
  have hregion := residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hregion
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  cases hlabel : i.1 with
  | inr k =>
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, ⟨hlabel, hn⟩⟩⟩
  | inl u =>
      have hu : u = () := Subsingleton.elim _ _
      subst u
      obtain ⟨s₀, hcentre⟩ := originalSelected_sheetLabel_has_sheetCentre
        hnonescape hne n hlabel
      have hsrc := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
        periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n hn
      have hball : dist z (pairToPlane (s₀, 0)) <
          periodicOriginalSelectedRadius hnonescape hne n := by
        change dist z (i.2 : Plane) <
          1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1) at hsrc
        simpa only [i, hcentre, periodicOriginalSelectedRadius] using hsrc
      have hcoord := (periodic_sheetCentre_ball_coordinates
        (p := planeToPair z) (by simpa only [pairToPlane_planeToPair] using hball)).2
      have hlt : (planeToPair z).2 < 1 := by
        exact (lt_of_le_of_lt (le_abs_self _) hcoord).trans_le
          (originalSelected_radius_le_one hnonescape hne n)
      exact False.elim ((not_lt_of_ge hy.le) hlt)

/-- The original isolated-labelled union has strictly positive physical
Gaussian mass. A small open patch above the root `(0,1)` is covered by the
near-level allocation, and sheet-centred balls never reach height one. -/
theorem originalSelectedIsolatedLabelUnion_prior_pos
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    0 < periodicStandardGaussianPrior
      (originalSelectedIsolatedLabelUnion hnonescape hne) := by
  let root : Plane := pairToPlane (periodicIsolatedPoint 0)
  let near : Set Plane := residualNearLevelSet periodicNSRSSkeleton
    (Classical.choose hnonescape)
  let upper : Set Plane := {z | 1 < (planeToPair z).2}
  have hnearOpen : IsOpen near := by
    exact (isOpen_lt
      ((periodicNSRSSkeleton_hasCleanStratumCompatibility.1.continuous.sub
        continuous_const).norm) continuous_const)
  have hroot : root ∈ near := by
    change ‖periodicNSRSSkeleton.residual root‖ < Classical.choose hnonescape
    have hz : root ∈ periodicNSRSSkeleton.zeroFibre := by
      change periodicNSRSSkeleton.residual root = 0
      simp only [root, NSRSFibreSkeleton.residual, periodicNSRSSkeleton,
        periodicPlaneForward, periodicPlaneTarget, planeToPair_pairToPlane]
      rw [periodicMixedForward_isolatedPoint]
      simp [pairToPlane]
    rw [hz]
    simpa using (Classical.choose_spec hnonescape).1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hnearOpen root hroot
  let delta : ℝ := r / 4
  let z : Plane := pairToPlane ((0 : ℝ), 1 + delta)
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hsqrt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hdiff : z - root = pairToPlane (0, delta) := by
    dsimp [z, root, periodicIsolatedPoint]
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      ← pairToPlaneLinear_apply, ← map_sub]
    congr 1
    ext <;> simp [delta]
  have hdist : dist z root < r := by
    rw [dist_eq_norm, hdiff]
    calc
      ‖pairToPlane (0, delta)‖ ≤ Real.sqrt 2 * ‖(0, delta)‖ :=
        norm_pairToPlane_le_sqrt_two_prod_norm _
      _ = Real.sqrt 2 * delta := by
        simp [Prod.norm_def, abs_of_pos hdelta, hdelta.le]
      _ < r := by dsimp [delta]; nlinarith
  have hz : z ∈ near := hball (Metric.mem_ball.mpr hdist)
  have hupper : z ∈ upper := by
    dsimp [upper, z]
    simpa [planeToPair_pairToPlane] using (show 1 < 1 + delta by linarith)
  have hopen : IsOpen (near ∩ upper) := by
    apply hnearOpen.inter
    exact isOpen_lt continuous_const (continuous_snd.comp continuous_planeToPair)
  letI : MeasureTheory.Measure.IsOpenPosMeasure periodicStandardGaussianPrior :=
    gaussianPrior_openPos
  have hpos : 0 < periodicStandardGaussianPrior (near ∩ upper) :=
    hopen.measure_pos _ ⟨z, hz, hupper⟩
  exact hpos.trans_le (measure_mono (fun z hz =>
    above_sheet_selected_is_isolated hnonescape hne hz.1 hz.2))

/-- Countable subadditivity converts the positive isolated-labelled union
into one positive-mass cell of the literal chosen disjoint allocation. -/
theorem exists_positive_originalSelected_isolated_owner_cell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ i : originalSelectedIsolatedIndices hnonescape hne,
      0 < periodicStandardGaussianPrior
        (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1) := by
  let C : originalSelectedIsolatedIndices hnonescape hne → Set Plane := fun i =>
    nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1
  have hunion : originalSelectedIsolatedLabelUnion hnonescape hne = ⋃ i, C i := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
      exact Set.mem_iUnion.mpr ⟨⟨n, ⟨k, hk.1⟩⟩, hk.2⟩
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      obtain ⟨k, hk⟩ := i.2
      exact Set.mem_iUnion.mpr ⟨i.1, Set.mem_iUnion.mpr ⟨k, ⟨hk, hi⟩⟩⟩
  by_contra hnone
  have hzero : ∀ i : originalSelectedIsolatedIndices hnonescape hne,
      periodicStandardGaussianPrior (C i) = 0 := by
    intro i
    exact nonpos_iff_eq_zero.mp (le_of_not_gt (fun hi => hnone ⟨i, hi⟩))
  have hsum : periodicStandardGaussianPrior (⋃ i, C i) = 0 := by
    apply nonpos_iff_eq_zero.mp
    calc
      periodicStandardGaussianPrior (⋃ i, C i) ≤
          ∑' i, periodicStandardGaussianPrior (C i) := measure_iUnion_le _
      _ = 0 := by simp [hzero]
  exact (ne_of_gt (originalSelectedIsolatedLabelUnion_prior_pos hnonescape hne))
    (hunion ▸ hsum)

/-- Every literal isolated root has positive live intrinsic `G_q` density. -/
theorem isolated_rootGq_pos (q : ℕ) (k : ℤ) :
    0 < closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint k)) := by
  have hgram : 0 < periodicNSRSSkeleton.normalGram
      (pairToPlane (periodicIsolatedPoint k)) := by
    rw [periodicNSRSSkeleton_normalGram_at_isolatedPoint]
    exact Real.pi_pos
  have hfloor := gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
    q periodicNSRSSkeleton periodicNSRSSkeleton_contDiff
    (pairToPlane (periodicIsolatedPoint k)) hgram
  exact (div_pos (by unfold NSRSFibreSkeleton.gaussianWeight; exact Real.exp_pos _) hgram).trans_le hfloor

/-- If one of the literal disjointified isolated owner cells has positive
physical Gaussian mass, its exact unweighted chart image charge is positive. -/
theorem imageJ_pos_of_positive_owner_cell
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (i : originalSelectedIsolatedIndices hnonescape hne)
    (hcell : 0 < periodicStandardGaussianPrior
      (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1)) :
    0 < originalSelectedIsolatedRootGqImageJCharge q hnonescape hne i := by
  obtain ⟨k, hk⟩ := i.2
  have hroot : 0 < closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2 := by
    rw [originalSelected_isolatedLabel_has_rootCentre hnonescape hne i.1 k hk]
    exact isolated_rootGq_pos q k
  exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr hroot)) (ne_of_gt hcell)

/-- A fixed positive unweighted image charge cannot be bounded by `C ε²`
uniformly over every positive noise scale for any finite constant `C`. -/
theorem no_uniform_quadratic_imageJ_bound_of_positive_owner_cell
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (i : originalSelectedIsolatedIndices hnonescape hne)
    (hcell : 0 < periodicStandardGaussianPrior
      (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1))
    (C : ℝ) :
    ¬ ∀ epsilon : ℝ, 0 < epsilon →
      originalSelectedIsolatedRootGqImageJCharge q hnonescape hne i ≤
        ENNReal.ofReal (C * epsilon ^ 2) := by
  intro hbound
  have hpos := imageJ_pos_of_positive_owner_cell q hnonescape hne i hcell
  have hreal : Filter.Tendsto (fun epsilon : ℝ => C * epsilon ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : ContinuousAt (fun epsilon : ℝ => C * epsilon ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Filter.Tendsto (fun epsilon : ℝ => ENNReal.ofReal (C * epsilon ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal hreal
  have hzero : originalSelectedIsolatedRootGqImageJCharge q hnonescape hne i ≤ 0 := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds) hlim
    filter_upwards [self_mem_nhdsWithin] with epsilon heps
    exact hbound epsilon heps
  exact (not_le_of_gt hpos) hzero

/-- For the actual original chosen allocation, the unweighted isolated
image-charge sum has a positive fixed summand. Consequently no finite real
constant gives a uniform `C ε²` bound as positive noise tends to zero. -/
theorem no_uniform_quadratic_originalSelected_isolated_imageJ_sum
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (C : ℝ) :
    ¬ ∀ epsilon : ℝ, 0 < epsilon →
      (∑' i : originalSelectedIsolatedIndices hnonescape hne,
        originalSelectedIsolatedRootGqImageJCharge q hnonescape hne i) ≤
          ENNReal.ofReal (C * epsilon ^ 2) := by
  obtain ⟨i, hi⟩ := exists_positive_originalSelected_isolated_owner_cell
    hnonescape hne
  intro hbound
  apply no_uniform_quadratic_imageJ_bound_of_positive_owner_cell
    q hnonescape hne i hi C
  intro epsilon hepsilon
  exact (ENNReal.le_tsum i).trans (hbound epsilon hepsilon)

end
end VPSP.N2PeriodicOriginalSelectedIsolatedImageJPositiveCell20260927

#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedImageJPositiveCell20260927.originalSelectedIsolatedLabelUnion_prior_pos
#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedImageJPositiveCell20260927.exists_positive_originalSelected_isolated_owner_cell
#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedImageJPositiveCell20260927.no_uniform_quadratic_originalSelected_isolated_imageJ_sum
