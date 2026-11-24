import Research.NoiseSelectedRectification.G1_2AffineJointCanonicalChildBridge20260924
import Research.NoiseSelectedRectification.G1_2RefinedSourceWindowCountableAllocation20260921
import Research.NoiseSelectedRectification.G2_2AffineCommonWindowRetainedAllocation20260924
import Research.NoiseSelectedRectification.G2_2AffineRetainedAllocationAreaClosure20260924

/-!
# The real affine canonical first child is a relative neighbourhood

The promoted near-level allocation is disjointified.  Its zeroth cell is
therefore still its original open canonical source.  This file identifies the
literal source base already exported at index zero and proves that the
corresponding literal affine canonical child is a relative neighbourhood of
that base in the exact zero fibre.

This does not identify that canonical base with the centre chosen by an
independent anchored allocation.
-/

namespace VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924

open Filter Set Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921
open VPSP.G2_2AffineCommonWindowRetainedAllocation20260924
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSCountableTangentBallAreaReassembly20260921
open VPSP.P2NSRSZeroFibreKernelRankPartition20260921
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923
open VPSP.G1_2AffineSheetFloorRefinedAllocation20260923
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineAnchoredCommonInverseWindow20260924
open VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924
open VPSP.G2_2AffineFirstCellPhysicalBaseRetention20260924
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.G2_2AffineRetainedAllocationAreaClosure20260924
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open MeasureTheory Metric

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The literal base of the exact canonical source used at allocation index
zero. -/
abbrev affineCanonicalFirstBase
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) : Plane :=
  nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne 0

/-- The exported base belongs to the exact canonical allocation source at
index zero. -/
theorem affineCanonicalFirstBase_mem_source
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    affineCanonicalFirstBase hnonescape hne ∈
      nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne 0 := by
  rw [nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex]
  exact mem_reciprocalGridCanonicalOwnedCOVCellSource
    affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership _ _

/-- At index zero, the literal affine canonical child is exactly its open
canonical source intersected with the exact zero fibre. -/
theorem affineCanonicalChild_zero_eq_source_inter_zeroFibre
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    affineCanonicalChild hnonescape hne 0 =
      nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne 0 ∩
        affineSheetNSRSSkeleton.zeroFibre := by
  change nearLevelCanonicalAllocatedStratumSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne 0 = _
  rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne 0]
  congr 1
  simp [nearLevelCanonicalAllocatedCell, disjointifyCover]

/-- The actual first canonical child is a relative zero-fibre neighbourhood
of the actual source base used to generate that same child. -/
theorem affineCanonicalChild_zero_mem_nhdsWithin_firstBase
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    affineCanonicalChild hnonescape hne 0 ∈
      nhdsWithin (affineCanonicalFirstBase hnonescape hne)
        affineSheetNSRSSkeleton.zeroFibre := by
  rw [affineCanonicalChild_zero_eq_source_inter_zeroFibre]
  have hsource : nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne 0 ∈
      nhds (affineCanonicalFirstBase hnonescape hne) :=
    (isOpen_canonicalSourceOfIndex affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership _).mem_nhds
      (affineCanonicalFirstBase_mem_source hnonescape hne)
  simpa [inter_comm] using
    (inter_mem_nhdsWithin affineSheetNSRSSkeleton.zeroFibre hsource)

/-- Front-load a prescribed literal zero-fibre point into the refined-source
enumeration.  This is the minimal typed middleware needed to make label zero
of a later anchored producer share a caller-selected centre. -/
theorem exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre_center_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (hopen : ∀ x, IsOpen (commonWindow x))
    (hmem : ∀ x, (x : NSRSAmbient d) ∈ commonWindow x)
    (x₀ : data.zeroFibre) :
    ∃ centers : ℕ → data.zeroFibre,
      centers 0 = x₀ ∧
      let U : ℕ → Set (NSRSAmbient d) := fun n =>
        refinedSourceWindowNeighborhood data hclean howner commonWindow (centers n)
      (∀ n, IsOpen (U n)) ∧
      (∀ n, MeasurableSet (disjointifyCover U n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
      data.zeroFibre ⊆ ⋃ n, disjointifyCover U n ∧
      (∀ n, disjointifyCover U n ⊆ U n) := by
  obtain ⟨old, hopenOld, _hmeasOld, _hdisjointOld, hcoverOld, _hsubOld⟩ :=
    exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
      data hclean howner commonWindow hopen hmem ⟨x₀, x₀.property⟩
  let centers : ℕ → data.zeroFibre
    | 0 => x₀
    | n + 1 => old n
  let U : ℕ → Set (NSRSAmbient d) := fun n =>
    refinedSourceWindowNeighborhood data hclean howner commonWindow (centers n)
  refine ⟨centers, rfl, ?_, ?_, pairwiseDisjoint_disjointifyCover U, ?_, ?_⟩
  · intro n
    exact (refinedSourceWindowNeighborhood_isOpen_mem data hclean howner
      commonWindow hopen hmem (centers n)).1
  · intro n
    apply measurableSet_disjointifyCover
    intro k
    exact (refinedSourceWindowNeighborhood_isOpen_mem data hclean howner
      commonWindow hopen hmem (centers k)).1.measurableSet
  · intro z hz
    have hzOld : z ∈ ⋃ n, disjointifyCover (fun k =>
        refinedSourceWindowNeighborhood data hclean howner commonWindow (old k)) n :=
      hcoverOld hz
    rw [iUnion_disjointifyCover_eq] at hzOld ⊢
    rcases Set.mem_iUnion.1 hzOld with ⟨n, hn⟩
    exact Set.mem_iUnion.2 ⟨n + 1, by simpa [U, centers] using hn⟩
  · intro n z hz
    exact hz.1

/-- Re-run the concrete affine retained-window producer with a prescribed
label-zero centre.  All fields are the same derived objects as in the original
producer; only the countable enumeration is front-loaded before
disjointification. -/
theorem exists_affineCommonWindowRetainedAllocation_center_zero
    (q : ℕ) (x₀ : affineSheetNSRSSkeleton.zeroFibre) :
    ∃ R : AffineCommonWindowRetainedAllocation q,
      R.A.allocation.anchored.center 0 = x₀ := by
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
  obtain ⟨centers, hcenter0eq, hopenU, hD, hdisjoint, hcover, hsub⟩ :=
    exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre_center_zero
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership selectedWindow hselectedOpen
      hselectedMem x₀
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
  have hzero : disjointifyCover U 0 = U 0 := by
    simp [disjointifyCover]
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
  let R : AffineCommonWindowRetainedAllocation q := {
    n := n
    A := A
    c := fun i => c (centers i)
    c_pos := fun i => hc (centers i)
    floor_open := fun i => hVopen (centers i)
    floor_lower := fun i z hz => hfloor (centers i) z hz
    area_reassembly := by simpa [A, floorAllocation, anchored] using hreassembly
    firstCell := ⟨by simpa [A, floorAllocation, anchored] using hopen0,
      by simpa [A, floorAllocation, anchored] using hcenter0⟩
    commonInverseWindow := hW
    commonInverseNeighborhood := hWN }
  refine ⟨R, ?_⟩
  simpa [R, A, floorAllocation, anchored] using hcenter0eq

/-- The exact source base at canonical index zero, now typed as a point of the
literal affine zero fibre. -/
noncomputable def affineCanonicalFirstZeroFibreBase
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    affineSheetNSRSSkeleton.zeroFibre :=
  ⟨affineCanonicalFirstBase hnonescape hne, by
    rw [affineSheetNSRSSkeleton_zeroFibre]
    change affineCanonicalFirstBase hnonescape hne ∈
      affineSheetNSRSSkeleton.stratum ()
    simpa only [Subsingleton.elim
      (nearLevelCanonicalAllocationLabel affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne 0) ()] using
      (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne 0).property⟩

/-- The real affine retained-window producer can be aligned literally with
the real canonical first child: its anchored label-zero centre is the exact
base of canonical child zero, and that same child is a relative zero-fibre
neighbourhood of that same centre. -/
theorem exists_affineCommonWindowRetainedAllocation_firstCanonicalChild_local
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ R : AffineCommonWindowRetainedAllocation q,
      R.A.allocation.anchored.center 0 =
          affineCanonicalFirstZeroFibreBase hnonescape hne ∧
      affineCanonicalChild hnonescape hne 0 ∈
        nhdsWithin (R.A.allocation.anchored.center 0 : Plane)
          affineSheetNSRSSkeleton.zeroFibre := by
  obtain ⟨R, hR⟩ := exists_affineCommonWindowRetainedAllocation_center_zero q
    (affineCanonicalFirstZeroFibreBase hnonescape hne)
  refine ⟨R, hR, ?_⟩
  rw [hR]
  exact affineCanonicalChild_zero_mem_nhdsWithin_firstBase hnonescape hne

/-- With the aligned producer, the formerly conditional retained-allocation
area closure applies to canonical child zero without an extra local-incidence
hypothesis.  The nonescape witness remains explicit because it is part of the
literal canonical allocation itself. -/
theorem exists_aligned_labelZero_firstCanonicalChild_areaCertificate
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership) :
    ∃ R : AffineCommonWindowRetainedAllocation q,
      ∃ r c δ : ℝ,
        AffineSelectedSquareCommonCertifiedWindow R.A 0
          (R.commonInverseWindow 0)
          (Classical.choice (exists_affineAnchoredCertifiedAreaWindow R.A 0)) r c δ ∧
        AffineSameCrossImageAreaCertificate R.A hnonescape
          affineSheet_zeroFibre_nonempty
          (affineSquareAmbientPullback
            (affineSheetGlobalProductCoordinate
              (R.A.allocation.anchored.center 0 : Plane)) δ) 0 0 := by
  obtain ⟨R, _hcenter, hlocal⟩ :=
    exists_affineCommonWindowRetainedAllocation_firstCanonicalChild_local q
      hnonescape affineSheet_zeroFibre_nonempty
  obtain ⟨r, c, δ, H, C⟩ :=
    VPSP.G2_2AffineRetainedAllocationAreaClosure20260924.AffineCommonWindowRetainedAllocation.exists_labelZero_areaCertificate
      R hnonescape 0 hlocal
  exact ⟨R, r, c, δ, H, C⟩

end
end VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924

#print axioms VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924.affineCanonicalFirstBase_mem_source
#print axioms VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924.affineCanonicalChild_zero_eq_source_inter_zeroFibre
#print axioms VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924.affineCanonicalChild_zero_mem_nhdsWithin_firstBase
#print axioms VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924.exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre_center_zero
#print axioms VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924.exists_affineCommonWindowRetainedAllocation_center_zero
#print axioms VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924.exists_affineCommonWindowRetainedAllocation_firstCanonicalChild_local
#print axioms VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924.exists_aligned_labelZero_firstCanonicalChild_areaCertificate
