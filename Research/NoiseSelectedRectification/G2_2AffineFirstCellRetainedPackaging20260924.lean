import Research.NoiseSelectedRectification.P2NSRSParameterizedCommonWindowAreaAssembly20260923
import Research.NoiseSelectedRectification.G1_2AffineSheetContinuousFloorAllocation20260924
import Research.NoiseSelectedRectification.G2_2AffineFirstCellPhysicalBaseRetention20260924
import Research.NoiseSelectedRectification.G2_2AffineRetainedRadiusAreaCertificate20260924
import Research.NoiseSelectedRectification.P2NSRSFixedSourceCommonWindow

/-!
# Concrete affine first-cell retained packaging

This file replays the real parameterized refined-cover constructor and keeps
the label-zero facts which its older existential interface discarded.  It
then packages the concrete affine allocation together with one same-centre
positive closed ball carrying both literal inverse agreement and the exact
all-subcell area formula.

Only label zero is asserted open and centred.  No containment of the whole
returned tangent cell in the independently selected inverse ball, canonical
child incidence, charge estimate, or general G2 conclusion is claimed.
-/

namespace VPSP.G2_2AffineFirstCellRetainedPackaging20260924

open MeasureTheory Set Metric Topology
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.G1_2AmbientBallRestrictedLocalActualSection20260921
open VPSP.P2NSRSCountableTangentBallAreaReassembly20260921
open VPSP.P2NSRSZeroFibreKernelRankPartition20260921
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921
open VPSP.P2NSRSParameterizedCommonWindowAreaAssembly20260923
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineSheetFloorRefinedAllocation20260923
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.P2NSRSClosedGridTaylor
open VPSP.G2_2AffineFirstCellPhysicalBaseRetention20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.P2NSRSFixedSourceCommonWindow

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The real parameterized area constructor, with the label-zero topology
retained from its literal `disjointifyCover` implementation. -/
theorem exists_parameterized_actualSlice_zeroFibre_area_assembly_firstCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (hopen : ∀ z, IsOpen (commonWindow z))
    (hmem : ∀ z, (z : NSRSAmbient d) ∈ commonWindow z)
    (hdim : ∀ z : data.zeroFibre,
      Module.finrank ℝ
        (fderiv ℝ (derivativeRangeResidual data.forward (z : NSRSAmbient d))
          (z : NSRSAmbient d)).toLinearMap.ker = n) :
    ∃ centers : ℕ → data.zeroFibre,
      ∃ B : ℕ → Set (NSRSAmbient d),
      ∃ cell : (i : ℕ) →
        Set ((fderiv ℝ (derivativeRangeResidual data.forward (centers i))
          (centers i)).toLinearMap.ker),
        (∀ i, MeasurableSet (B i)) ∧
        Pairwise (Function.onFun Disjoint B) ∧
        data.zeroFibre ⊆ ⋃ i, B i ∧
        (∀ i, MeasurableSet (cell i)) ∧
        (∀ i, ContinuousOn (actualZeroSlice data hclean (centers i : NSRSAmbient d)) (cell i)) ∧
        (∀ i, actualZeroSlice data hclean (centers i) '' cell i =
          B i ∩ data.zeroFibre) ∧
        (∀ i, actualZeroSlice data hclean (centers i) '' cell i ⊆
          commonWindow (centers i)) ∧
        IsOpen (B 0) ∧
        (centers 0 : NSRSAmbient d) ∈ B 0 ∧
        Measure.euclideanHausdorffMeasure n data.zeroFibre = ∑' i,
          ∫⁻ t in cell i, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean (centers i)
              ((euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (centers i) (centers i)).fst, t))) ∂
                (Measure.euclideanHausdorffMeasure n) := by
  classical
  have hstratum : ∀ z : data.zeroFibre, ∃ alpha : ι,
      (z : NSRSAmbient d) ∈ data.stratum alpha := by
    intro z
    have hz : (z : NSRSAmbient d) ∈ ⋃ alpha, data.stratum alpha := by
      rw [← data.zeroFibre_eq_iUnion]
      exact z.property
    exact Set.mem_iUnion.mp hz
  choose alpha hzalpha using hstratum
  choose r s ε hr hs hε hcompact hC htarget hB hlocal using fun z =>
    exists_owned_ambient_ball_restricted_local_section_graph_area
      data hclean howner (alpha z) (hzalpha z)
  let selectedWindow : data.zeroFibre → Set (NSRSAmbient d) :=
    fun z => commonWindow z ∩ Metric.ball (z : NSRSAmbient d) (ε z)
  have hselectedOpen : ∀ z, IsOpen (selectedWindow z) := by
    intro z
    exact (hopen z).inter Metric.isOpen_ball
  have hselectedMem : ∀ z, (z : NSRSAmbient d) ∈ selectedWindow z := by
    intro z
    exact ⟨hmem z, Metric.mem_ball_self (hε z)⟩
  obtain ⟨centers, hopenU, hD, hdisjoint, hcover, hsub⟩ :=
    exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
      data hclean howner selectedWindow hselectedOpen hselectedMem hne
  let U : ℕ → Set (NSRSAmbient d) := fun i =>
    refinedSourceWindowNeighborhood data hclean howner selectedWindow (centers i)
  have hBzero : ∀ i, MeasurableSet (disjointifyCover U i ∩ data.zeroFibre) := by
    intro i
    refine (hD i).inter ?_
    rw [data.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun beta => data.stratum_measurable beta
  choose cell hcellmeas hcellbound hcellcoord hback hfwd hcontinuous harea using fun i =>
    hlocal (centers i) (disjointifyCover U i ∩ data.zeroFibre) (hBzero i) (by
      intro y hy
      have hyU : y ∈ U i := hsub i hy.1
      exact ⟨hyU.2.2, hy.2⟩)
  have himage : ∀ i, actualZeroSlice data hclean (centers i) '' cell i =
      disjointifyCover U i ∩ data.zeroFibre := by
    intro i
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hfwd i t ht
    · intro hy
      rcases hback i y hy with ⟨t, ht, hty⟩
      exact ⟨t, ht, hty⟩
  have hfloor : ∀ i, actualZeroSlice data hclean (centers i) '' cell i ⊆
      commonWindow (centers i) := by
    intro i y hy
    have hyB : y ∈ disjointifyCover U i ∩ data.zeroFibre := (himage i) ▸ hy
    have hyU : y ∈ U i := hsub i hyB.1
    exact hyU.2.1
  have hzero : disjointifyCover U 0 = U 0 := disjointifyCover_zero_eq U
  have hopen0 : IsOpen (disjointifyCover U 0) := by
    rw [hzero]
    exact hopenU 0
  have hcenter0 : (centers 0 : NSRSAmbient d) ∈ disjointifyCover U 0 := by
    rw [hzero]
    exact (refinedSourceWindowNeighborhood_isOpen_mem data hclean howner
      selectedWindow hselectedOpen hselectedMem (centers 0)).2
  refine ⟨centers, disjointifyCover U, cell, hD, hdisjoint, hcover,
    hcellmeas, hcontinuous, himage, hfloor, hopen0, hcenter0, ?_⟩
  apply euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_actualSlice_area
    data hclean n (fun i => (centers i : NSRSAmbient d)) cell (disjointifyCover U) (fun i =>
      ∫⁻ t in cell i, ENNReal.ofReal
        (normalGramFactor (actualTangentMap data hclean (centers i)
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (centers i) (centers i)).fst, t))) ∂
            (Measure.euclideanHausdorffMeasure n))
  · exact hD
  · exact hdisjoint
  · exact hcover
  · exact himage
  · intro i
    simpa only [hdim (centers i)] using harea i

/-- One same-centre positive radius on which both the literal inverse-germ
agreement and the exact affine `volume = H¹(image)` identity hold. -/
structure AffineFirstCellClosedBallMiddleware
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) where
  radius : ℝ
  radius_pos : 0 < radius
  coordinateBall_subset_target : closedBall
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center 0 : Plane)
        (A.allocation.anchored.center 0 : Plane)) radius ⊆
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center 0 : Plane)).target
  actual_eq_chart_symm : ∀ t,
    WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center 0 : Plane)
        (A.allocation.anchored.center 0 : Plane)).fst, t) ∈
      closedBall
        (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (A.allocation.anchored.center 0 : Plane)
          (A.allocation.anchored.center 0 : Plane)) radius →
    actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center 0 : Plane) t =
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center 0 : Plane)).symm
          (WithLp.toLp 2
            ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
              (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
              (A.allocation.anchored.center 0 : Plane)
              (A.allocation.anchored.center 0 : Plane)).fst, t))
  subcell_area : ∀ s ⊆ closedBall
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center 0 : Plane)
        (A.allocation.anchored.center 0 : Plane)).snd radius,
    MeasurableSet s →
      volume s = Measure.euclideanHausdorffMeasure 1
        (actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center 0 : Plane) '' s)

/-- A concrete affine allocation retaining the label-zero neighbourhood and
the same-centre inverse/area ball, in addition to the original floor and
Hausdorff reassembly payload. -/
structure AffineFirstCellRetainedAllocation (q : ℕ) where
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
  closedBallMiddleware : AffineFirstCellClosedBallMiddleware A

/-- The concrete affine constructor produces the retained package without any
caller-supplied topology, inverse-window, or area premise. -/
theorem exists_affineFirstCellRetainedAllocation (q : ℕ) :
    Nonempty (AffineFirstCellRetainedAllocation q) := by
  choose c hc V hVopen hxV hfloor using fun x : affineSheetNSRSSkeleton.zeroFibre =>
    exists_affineSheet_open_floorDomain_at_zeroFibre q x
  obtain ⟨n, hdim⟩ := exists_common_tangentKer_dimension_of_common_normalRank
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheet_zeroFibre_nonempty 1 (fun z => affineSheet_normalRank_eq_one z)
  obtain ⟨centers, B, cell, hB, hdisjoint, hcover, hcell, hcontinuous,
    himage, hsubset, hopen0, hcenter0, harea⟩ :=
    exists_parameterized_actualSlice_zeroFibre_area_assembly_firstCell
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership affineSheet_zeroFibre_nonempty n V
      hVopen hxV hdim
  let anchored : ZeroFibreAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility :=
    { center := centers
      ambientCell := B
      tangentCell := cell
      ambient_measurable := hB
      ambient_pairwise_disjoint := hdisjoint
      zeroFibre_covered := hcover
      tangent_measurable := hcell
      slice_image_eq := himage }
  let floorAllocation : FloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility :=
    { anchored := anchored
      floorDomain := fun i => V (centers i)
      slice_image_subset_floor := hsubset }
  let A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility :=
    { allocation := floorAllocation
      continuousOn_actualZeroSlice := hcontinuous }
  have hstratum0 : (A.allocation.anchored.center 0 : Plane) ∈ affineSheetPlaneStratum () := by
    rw [← affineSheetNSRSSkeleton_zeroFibre]
    exact (A.allocation.anchored.center 0).property
  obtain ⟨rI, hrI, _hcompactI, _hmeasI, htargetI, hinverseI⟩ :=
    exists_owned_common_euclidean_topological_zeroSlice_window
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership () hstratum0
  obtain ⟨Warea⟩ := exists_affineAnchoredCertifiedAreaWindow A 0
  let ρ := min rI Warea.radius
  have hρ : 0 < ρ := lt_min hrI Warea.radius_pos
  have hρI : ρ ≤ rI := min_le_left _ _
  have hρA : ρ ≤ Warea.radius := min_le_right _ _
  let W : AffineFirstCellClosedBallMiddleware A :=
    { radius := ρ
      radius_pos := hρ
      coordinateBall_subset_target := by
        intro z hz
        exact htargetI (closedBall_subset_closedBall hρI hz)
      actual_eq_chart_symm := by
        intro t ht
        exact (hinverseI t (closedBall_subset_closedBall hρI ht)).1
      subcell_area := by
        intro s hs hmeas
        exact Warea.subcell_area s
          (hs.trans (closedBall_subset_closedBall hρA)) hmeas }
  refine ⟨{
    n := n
    A := A
    c := fun i => c (centers i)
    c_pos := fun i => hc (centers i)
    floor_open := fun i => hVopen (centers i)
    floor_lower := fun i z hz => hfloor (centers i) z hz
    area_reassembly := ?_
    firstCell := ⟨?_, ?_⟩
    closedBallMiddleware := W }⟩
  · simpa [A, floorAllocation, anchored] using harea
  · simpa [A, floorAllocation, anchored] using hopen0
  · simpa [A, floorAllocation, anchored] using hcenter0

end
end VPSP.G2_2AffineFirstCellRetainedPackaging20260924

#print axioms VPSP.G2_2AffineFirstCellRetainedPackaging20260924.exists_parameterized_actualSlice_zeroFibre_area_assembly_firstCell
#print axioms VPSP.G2_2AffineFirstCellRetainedPackaging20260924.exists_affineFirstCellRetainedAllocation
