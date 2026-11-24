import Research.NoiseSelectedRectification.G2_2AffineFirstCellRetainedPackaging20260924
import Research.NoiseSelectedRectification.G2_2AffineAnchoredCommonInverseWindow20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924

/-!
# Common-window retention in the concrete affine allocation

This file replays the fixed-source and parameterized producers while retaining
the common inverse window from which each returned tangent cell was cut.
-/

namespace VPSP.G2_2AffineCommonWindowRetainedAllocation20260924

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry VPSP.P1RankSelectedProductCoV
open VPSP.P1CleanStratumLocalRecognition VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFixedSourceCommonWindow VPSP.P2NSRSLocalChart
open VPSP.P2NSRSFixedSourceWindowImageSubset
open VPSP.P2NSRSFixedSourceTangentBallBorelArea
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualBochnerSliceArea
open VPSP.P2ActualInverseTangentJacobian
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921
open VPSP.P2NSRSCountableTangentBallAreaReassembly20260921
open VPSP.P2NSRSZeroFibreKernelRankPartition20260921
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineSheetFloorRefinedAllocation20260923
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.P2NSRSClosedGridTaylor
open VPSP.G2_2AffineAnchoredCommonInverseWindow20260924
open VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924
open VPSP.G2_2AffineFirstCellPhysicalBaseRetention20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The fixed-source area producer with the inverse equality retained at the
same radius used in its Borel pullback cell. -/
theorem exists_owned_common_window_tangentBall_borel_pullback_area_retained
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      let C := closedBall p0 r
      IsCompact C ∧ MeasurableSet C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target ∧
      (∀ t, WithLp.toLp 2 (p0.fst, t) ∈ C →
        actualZeroSlice data hclean x t =
          (euclideanRankSelectedProductChart data.forward hf x).symm
            (WithLp.toLp 2 (p0.fst, t))) ∧
      ContinuousOn (actualZeroSlice data hclean x) (closedBall p0.snd s) ∧
      ∀ B : Set (NSRSAmbient d), MeasurableSet B →
        B ⊆ actualZeroSlice data hclean x '' closedBall p0.snd (min (r / 2) s) →
        let cell := closedBall p0.snd (min (r / 2) s) ∩
          ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' C ∩
            (actualZeroSlice data hclean x) ⁻¹' B)
        MeasurableSet cell ∧
        actualZeroSlice data hclean x '' cell = B ∧
        Measure.euclideanHausdorffMeasure n (actualZeroSlice data hclean x '' cell) =
          ∫⁻ t in cell, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
            ∂(Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  classical
  obtain ⟨r, hr, hcompact, hC, htarget, hcommon⟩ :=
    exists_owned_common_euclidean_topological_zeroSlice_window data hclean howner alpha hx
  obtain ⟨sArea, hsArea, _hderiv, harea⟩ :=
    exists_owned_actualZeroSlice_area_formula data hclean x howner alpha hx
  obtain ⟨sContinuous, hsContinuous, hcontinuous, _⟩ :=
    exists_actualSlice_continuous_density_closedBall data hclean x howner alpha hx
  let s := min sArea sContinuous
  have hs : 0 < s := lt_min hsArea hsContinuous
  have hs_area : closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd s ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd sArea :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hs_continuous : closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd s ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd sContinuous :=
    closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨r, s, hr, hs, hcompact, hC, htarget,
    (fun t ht => (hcommon t ht).1), hcontinuous.mono hs_continuous, ?_⟩
  intro B hB hBball
  let q := min (r / 2) s
  let C := closedBall
    (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x) r
  let cell := closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd q ∩
    ((fun t => WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t)) ⁻¹' C ∩
      (actualZeroSlice data hclean x) ⁻¹' B)
  have hcoordinate : Continuous (fun t => WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t)) :=
    (WithLp.homeomorphProd 2
      (fderiv ℝ data.forward x).toLinearMap.range
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker).symm.continuous.comp
        (continuous_const.prodMk continuous_id)
  have hpull_meas : MeasurableSet
      ((fun t => WithLp.toLp 2
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t)) ⁻¹' C ∩
        (actualZeroSlice data hclean x) ⁻¹' B) := by
    obtain ⟨hm, _⟩ := borel_subset_actualImage_pullback
      (C := C) (hC := hC) (coordinate := fun t => WithLp.toLp 2
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t))
      (hcoordinate := hcoordinate)
      (localInverse := (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm)
      (fallback := fun _ => x)
      (hlocal := (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).continuousOn_symm.mono htarget)
      (hfallback := continuous_const.continuousOn)
      (actual := actualZeroSlice data hclean x)
      (hactual := fun t ht => (hcommon t ht).1)
      (B := B) (hB := hB) (hBsub := by
      intro y hy
      rcases hBball hy with ⟨t, ht, rfl⟩
      refine ⟨t, ?_, rfl⟩
      change WithLp.toLp 2
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst, t) ∈ C
      have hp0 : WithLp.toLp 2
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst,
           (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).snd) =
          euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x := by
        apply WithLp.ofLp_injective
        exact Prod.eta _
      have heq : WithLp.toLp 2
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst, t) -
          euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x =
          WithLp.toLp 2 (0, t -
            (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).snd) := by
        rw [← hp0, ← WithLp.toLp_sub]
        congr 1
        ext <;> simp
      rw [mem_closedBall, dist_eq_norm, heq, WithLp.norm_toLp_snd]
      exact (mem_closedBall.mp ht).trans
        ((min_le_left _ _).trans (half_lt_self hr).le))
    exact hm
  have hcell_meas : MeasurableSet cell :=
    Metric.isClosed_closedBall.measurableSet.inter hpull_meas
  have hcell_image : actualZeroSlice data hclean x '' cell = B := by
    apply Subset.antisymm
    · rintro y ⟨t, ht, rfl⟩
      exact ht.2.2
    · intro y hy
      rcases hBball hy with ⟨t, ht, rfl⟩
      refine ⟨t, ⟨ht, ?_, hy⟩, rfl⟩
      exact (show WithLp.toLp 2
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t) ∈ C from by
        have hp0 : WithLp.toLp 2
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).fst,
             (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).snd) =
            euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x := by
          apply WithLp.ofLp_injective
          exact Prod.eta _
        have heq : WithLp.toLp 2
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).fst, t) -
            euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x =
            WithLp.toLp 2 (0, t -
              (euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) x x).snd) := by
          rw [← hp0, ← WithLp.toLp_sub]
          congr 1
          ext <;> simp
        rw [mem_closedBall, dist_eq_norm, heq, WithLp.norm_toLp_snd]
        exact (mem_closedBall.mp ht).trans ((min_le_left _ _).trans (half_lt_self hr).le))
  have hcell_sub : cell ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd s := by
    intro t ht
    exact (mem_closedBall.mp ht.1).trans (min_le_right _ _)
  obtain ⟨_howned, harea_cell⟩ := harea cell (hcell_sub.trans hs_area) hcell_meas
  exact ⟨hcell_meas, hcell_image, harea_cell⟩

/-- The ambient restriction producer with the exact common inverse equality
retained beside `hcellbound` and `hcellcoord`. -/
theorem exists_owned_ambient_ball_restricted_local_section_graph_area_retained
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r s ε : ℝ, 0 < r ∧ 0 < s ∧ 0 < ε ∧
      let C := closedBall p0 r
      let B := Metric.ball x ε ∩ data.zeroFibre
      C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target ∧
      (∀ t, WithLp.toLp 2 (p0.fst, t) ∈ C →
        actualZeroSlice data hclean x t =
          (euclideanRankSelectedProductChart data.forward hf x).symm
            (WithLp.toLp 2 (p0.fst, t))) ∧
      MeasurableSet B ∧
      ∀ B' : Set (NSRSAmbient d), MeasurableSet B' → B' ⊆ B →
        ∃ cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker),
          MeasurableSet cell ∧
          cell ⊆ closedBall p0.snd (min (r / 2) s) ∧
          (∀ t ∈ cell, WithLp.toLp 2 (p0.fst, t) ∈ C) ∧
          (∀ y ∈ B', ∃ t ∈ cell, actualZeroSlice data hclean x t = y) ∧
          (∀ t ∈ cell, actualZeroSlice data hclean x t ∈ B') ∧
          ContinuousOn (actualZeroSlice data hclean x) cell ∧
          Measure.euclideanHausdorffMeasure n (actualZeroSlice data hclean x '' cell) =
            ∫⁻ t in cell, ENNReal.ofReal
              (normalGramFactor (actualTangentMap data hclean x (p0.fst, t))) ∂
                (Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  classical
  obtain ⟨r, s, hr, hs, _hcompact, _hC, htarget, hcommon, hcontinuous, hlocal⟩ :=
    exists_owned_common_window_tangentBall_borel_pullback_area_retained
      data hclean howner alpha hx
  obtain ⟨ρ, c, hρ, _hc, hsource, _hdet, hrecognition⟩ :=
    exists_local_targetFibreC1COVCell data hclean alpha hx
      (rankSelectedOrthogonalProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x).symm
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let q := min (r / 2) s
  have hq : 0 < q := lt_min (half_pos hr) hs
  have hp0 : chart x = p0 :=
    euclideanRankSelectedProductChart_apply data.forward
      (hclean.1.of_le (by norm_num)) x x
  have hnear : chart ⁻¹' Metric.ball p0 q ∈ 𝓝 x := by
    rw [← hp0]
    exact chart.continuousAt (hsource (Metric.mem_ball_self hρ)) |>.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hq)
  obtain ⟨σ, hσ, hballσ⟩ := Metric.mem_nhds_iff.mp hnear
  let ε := min ρ σ
  have hε : 0 < ε := lt_min hρ hσ
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεσ : ε ≤ σ := min_le_right _ _
  have hBmeas : MeasurableSet (Metric.ball x ε ∩ data.zeroFibre) := by
    refine Metric.isOpen_ball.measurableSet.inter ?_
    rw [data.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun beta => data.stratum_measurable beta
  refine ⟨r, s, ε, hr, hs, hε, htarget, hcommon, hBmeas, ?_⟩
  intro B' hB' hBsub
  have hBimage : B' ⊆ actualZeroSlice data hclean x '' closedBall p0.snd q := by
    intro y hy
    have hyB := hBsub hy
    have hysource : y ∈ chart.source :=
      hsource (Metric.ball_subset_ball hερ hyB.1)
    have hycoord : chart y ∈ Metric.ball p0 q :=
      hballσ (Metric.ball_subset_ball hεσ hyB.1)
    have hyrange := (hrecognition y (Metric.ball_subset_ball hερ hyB.1)).mp
      (sub_eq_zero.mp hyB.2)
    have hp0fst : p0.fst = derivativeRangeProjection
        (fderiv ℝ data.forward x) data.target := by
      change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
      rw [forward_eq_target_of_mem_stratum data alpha hx]
    have hfst : (chart y).fst = p0.fst := by
      change (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x y).fst =
          derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)
      exact hyrange.1
    let t := (chart y).snd
    have hcoord : WithLp.toLp 2 (p0.fst, t) = chart y := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · exact hfst.symm.trans (WithLp.ofLp_fst (chart y)).symm
      · exact (WithLp.ofLp_snd (chart y)).symm
    have htq : t ∈ closedBall p0.snd q := by
      rw [mem_closedBall]
      have hp0pair : WithLp.toLp 2 (p0.fst, p0.snd) = p0 := by
        apply WithLp.ofLp_injective
        exact Prod.eta _
      have heq : WithLp.toLp 2 (p0.fst, t) - p0 =
          WithLp.toLp 2 (0, t - p0.snd) := by
        rw [← hp0pair, ← WithLp.toLp_sub]
        congr 1
        ext <;> simp
      have hdist : dist t p0.snd = dist (chart y) p0 := by
        rw [← hcoord, dist_eq_norm, dist_eq_norm, heq, WithLp.norm_toLp_snd]
      rw [hdist]
      exact hycoord.le
    refine ⟨t, htq, ?_⟩
    rw [hcommon t ?_, hcoord]
    exact chart.left_inv hysource
    rw [hcoord]
    exact mem_closedBall.mpr (hycoord.le.trans
      ((min_le_left _ _).trans (half_lt_self hr).le))
  dsimp only at hlocal
  obtain ⟨hcellmeas, himage, harea⟩ := hlocal B' hB' hBimage
  let cell := closedBall p0.snd q ∩
    ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' closedBall p0 r ∩
      (actualZeroSlice data hclean x) ⁻¹' B')
  refine ⟨cell, hcellmeas, ?_, ?_, ?_, ?_, ?_, harea⟩
  · intro t ht
    exact ht.1
  · intro t ht
    exact ht.2.1
  · intro y hy
    have hy' : y ∈ actualZeroSlice data hclean x '' cell := himage.symm ▸ hy
    exact hy'
  · intro t ht
    exact ht.2.2
  · exact hcontinuous.mono fun t ht =>
      (mem_closedBall.mp ht.1).trans (min_le_right _ _)

/-- The real affine floor allocation together with the common inverse window
which generated every returned tangent cell. -/
structure AffineCommonWindowRetainedAllocation (q : ℕ) where
  n : ℕ
  A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
  c : ℕ → ℝ≥0∞
  c_pos : ∀ i, 0 < c i
  floor_open : ∀ i, IsOpen (A.allocation.floorDomain i)
  floor_lower : ∀ i, ∀ z ∈ A.allocation.floorDomain i, c i ≤ ENNReal.ofReal
    (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z)
  area_reassembly : Measure.euclideanHausdorffMeasure n affineSheetNSRSSkeleton.zeroFibre =
    ∑' i, ∫⁻ t in A.allocation.anchored.tangentCell i, ENNReal.ofReal
      (normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane)
        ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (A.allocation.anchored.center i : Plane)
          (A.allocation.anchored.center i : Plane)).fst, t))) ∂
            (Measure.euclideanHausdorffMeasure n)
  firstCell : AffineFirstAmbientCellNeighborhood A
  commonInverseWindow : ∀ i, AffineAnchoredCommonInverseWindow A i
  commonInverseNeighborhood : ∀ i,
    AffineAnchoredCommonInverseNeighborhoodWindow (commonInverseWindow i)

/-- A premise-free replay of the concrete affine producer.  The window at
index `i` is definitionally the closed coordinate ball used to construct the
same returned `tangentCell i`. -/
theorem exists_affineCommonWindowRetainedAllocation (q : ℕ) :
    Nonempty (AffineCommonWindowRetainedAllocation q) := by
  classical
  choose c hc V hVopen hxV hfloor using fun x : affineSheetNSRSSkeleton.zeroFibre =>
    exists_affineSheet_open_floorDomain_at_zeroFibre q x
  obtain ⟨n, hdim⟩ := exists_common_tangentKer_dimension_of_common_normalRank
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheet_zeroFibre_nonempty 1 (fun z => affineSheet_normalRank_eq_one z)
  have hstratum : ∀ z : affineSheetNSRSSkeleton.zeroFibre,
      ∃ alpha : Unit, (z : Plane) ∈ affineSheetNSRSSkeleton.stratum alpha := by
    intro z
    have hz : (z : Plane) ∈ ⋃ alpha, affineSheetNSRSSkeleton.stratum alpha := by
      rw [← affineSheetNSRSSkeleton.zeroFibre_eq_iUnion]
      exact z.property
    exact Set.mem_iUnion.mp hz
  choose alpha hzalpha using hstratum
  choose r s ε hr hs hε htarget hcommon hB hlocal using fun z =>
    exists_owned_ambient_ball_restricted_local_section_graph_area_retained
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership (alpha z) (hzalpha z)
  let selectedWindow : affineSheetNSRSSkeleton.zeroFibre → Set Plane :=
    fun z => V z ∩ Metric.ball (z : Plane) (ε z)
  have hselectedOpen : ∀ z, IsOpen (selectedWindow z) := fun z =>
    (hVopen z).inter Metric.isOpen_ball
  have hselectedMem : ∀ z, (z : Plane) ∈ selectedWindow z := fun z =>
    ⟨hxV z, Metric.mem_ball_self (hε z)⟩
  obtain ⟨centers, hopenU, hD, hdisjoint, hcover, hsub⟩ :=
    exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership selectedWindow hselectedOpen
      hselectedMem affineSheet_zeroFibre_nonempty
  let U : ℕ → Set Plane := fun i =>
    refinedSourceWindowNeighborhood affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership selectedWindow (centers i)
  have hBzero : ∀ i, MeasurableSet
      (disjointifyCover U i ∩ affineSheetNSRSSkeleton.zeroFibre) := by
    intro i
    refine (hD i).inter ?_
    rw [affineSheetNSRSSkeleton.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun beta => affineSheetNSRSSkeleton.stratum_measurable beta
  choose cell hcellmeas hcellbound hcellcoord hback hfwd hcontinuous harea using fun i =>
    hlocal (centers i) (disjointifyCover U i ∩ affineSheetNSRSSkeleton.zeroFibre)
      (hBzero i) (by
        intro y hy
        have hyU : y ∈ U i := hsub i hy.1
        exact ⟨hyU.2.2, hy.2⟩)
  have himage : ∀ i, actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (centers i : Plane) '' cell i =
      disjointifyCover U i ∩ affineSheetNSRSSkeleton.zeroFibre := by
    intro i
    apply Subset.antisymm
    · rintro y ⟨t, ht, rfl⟩
      exact hfwd i t ht
    · intro y hy
      rcases hback i y hy with ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
  have hfloor' : ∀ i, actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (centers i : Plane) '' cell i ⊆
      V (centers i) := by
    intro i y hy
    have hyB := (himage i) ▸ hy
    exact (hsub i hyB.1).2.1
  have hzero : disjointifyCover U 0 = U 0 := disjointifyCover_zero_eq U
  have hopen0 : IsOpen (disjointifyCover U 0) := by
    rw [hzero]
    exact hopenU 0
  have hcenter0 : (centers 0 : Plane) ∈ disjointifyCover U 0 := by
    rw [hzero]
    exact (refinedSourceWindowNeighborhood_isOpen_mem affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership selectedWindow hselectedOpen
      hselectedMem (centers 0)).2
  let anchored : ZeroFibreAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility :=
    { center := centers
      ambientCell := disjointifyCover U
      tangentCell := cell
      ambient_measurable := hD
      ambient_pairwise_disjoint := hdisjoint
      zeroFibre_covered := hcover
      tangent_measurable := hcellmeas
      slice_image_eq := himage }
  let floorAllocation : FloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility :=
    { anchored := anchored
      floorDomain := fun i => V (centers i)
      slice_image_subset_floor := hfloor' }
  let A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility :=
    { allocation := floorAllocation
      continuousOn_actualZeroSlice := hcontinuous }
  have hreassembly : Measure.euclideanHausdorffMeasure n
      affineSheetNSRSSkeleton.zeroFibre = ∑' i,
      ∫⁻ t in cell i, ENNReal.ofReal
        (normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility (centers i : Plane)
          ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (centers i : Plane) (centers i : Plane)).fst, t))) ∂
              (Measure.euclideanHausdorffMeasure n) := by
    apply euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_actualSlice_area
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility n
      (fun i => (centers i : Plane)) cell (disjointifyCover U) (fun i =>
        ∫⁻ t in cell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility (centers i : Plane)
            ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
              (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
              (centers i : Plane) (centers i : Plane)).fst, t))) ∂
                (Measure.euclideanHausdorffMeasure n))
    · exact hD
    · exact hdisjoint
    · exact hcover
    · exact himage
    · intro i
      simpa only [hdim (centers i)] using harea i
  let hW : ∀ i, AffineAnchoredCommonInverseWindow A i := fun i => {
      window := closedBall
        (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (centers i : Plane) (centers i : Plane)) (r (centers i))
      window_subset_target := by
        simpa [A, floorAllocation, anchored] using htarget (centers i)
      actual_eq_chart_symm := by
        intro t ht
        simpa [A, floorAllocation, anchored, affineAnchoredFrozenCoordinate] using
          hcommon (centers i) t ht
      tangentCell_frozen_subset := by
        intro t ht
        simpa [A, floorAllocation, anchored, affineAnchoredFrozenCoordinate] using
          hcellcoord i t ht }
  have hWN : ∀ i, AffineAnchoredCommonInverseNeighborhoodWindow (hW i) := by
    intro i
    apply affineAnchoredCommonInverseNeighborhoodWindow_of_closedBall
      (hW i) (r (centers i)) (hr (centers i))
    rfl
  refine ⟨{
    n := n
    A := A
    c := fun i => c (centers i)
    c_pos := fun i => hc (centers i)
    floor_open := fun i => hVopen (centers i)
    floor_lower := fun i z hz => hfloor (centers i) z hz
    area_reassembly := ?_
    firstCell := ⟨?_, ?_⟩
    commonInverseWindow := hW
    commonInverseNeighborhood := hWN }⟩
  · simpa [A, floorAllocation, anchored] using hreassembly
  · simpa [A, floorAllocation, anchored] using hopen0
  · simpa [A, floorAllocation, anchored] using hcenter0

end
end VPSP.G2_2AffineCommonWindowRetainedAllocation20260924

#print axioms VPSP.G2_2AffineCommonWindowRetainedAllocation20260924.exists_owned_common_window_tangentBall_borel_pullback_area_retained
#print axioms VPSP.G2_2AffineCommonWindowRetainedAllocation20260924.exists_owned_ambient_ball_restricted_local_section_graph_area_retained
#print axioms VPSP.G2_2AffineCommonWindowRetainedAllocation20260924.exists_affineCommonWindowRetainedAllocation
