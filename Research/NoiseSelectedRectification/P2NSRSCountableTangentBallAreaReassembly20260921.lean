import Research.NoiseSelectedRectification.G1_2AmbientBallRestrictedLocalActualSection20260921
import Research.NoiseSelectedRectification.G1_2RefinedSourceWindowCountableAllocation20260921

/-!
# Countable reassembly of independently certified zero-fibre areas

This is the measure-theoretic assembly atom for the refined ambient-window
route.  It starts with arbitrary Borel, pairwise-disjoint ambient cells whose
zero-fibre restrictions cover the literal fibre.  It does **not** use the old
near-level allocation API.  Local actual-slice/area certificates are inputs;
the theorem only supplies their one-time countable aggregation.
-/

namespace VPSP.P2NSRSCountableTangentBallAreaReassembly20260921

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G1_2AmbientBallRestrictedLocalActualSection20260921
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921

noncomputable section

set_option maxHeartbeats 800000

/-- Any Borel pairwise-disjoint ambient family whose intersections with the
literal zero fibre cover that fibre reassembles its Hausdorff mass exactly.
The cells need not be an instance of the legacy near-level allocation. -/
theorem euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_cells
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (n : ℕ) (B : ℕ → Set (NSRSAmbient d))
    (hB : ∀ i, MeasurableSet (B i))
    (hdisjoint : Pairwise (Function.onFun Disjoint B))
    (hcover : data.zeroFibre ⊆ ⋃ i, B i) :
    Measure.euclideanHausdorffMeasure n data.zeroFibre =
      ∑' i, Measure.euclideanHausdorffMeasure n (B i ∩ data.zeroFibre) := by
  have hBzero : ∀ i, MeasurableSet (B i ∩ data.zeroFibre) := by
    intro i
    refine (hB i).inter ?_
    rw [NSRSFibreSkeleton.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun alpha => data.stratum_measurable alpha
  have hdisjointZero : Pairwise (Function.onFun Disjoint fun i => B i ∩ data.zeroFibre) := by
    intro i j hij
    exact (hdisjoint hij).mono (inter_subset_left) (inter_subset_left)
  have hunion : (⋃ i, B i ∩ data.zeroFibre) = data.zeroFibre := by
    apply Subset.antisymm
    · exact iUnion_subset fun i => inter_subset_right
    · intro z hz
      rcases Set.mem_iUnion.mp (hcover hz) with ⟨i, hzi⟩
      exact Set.mem_iUnion.mpr ⟨i, ⟨hzi, hz⟩⟩
  calc
    Measure.euclideanHausdorffMeasure n data.zeroFibre =
        Measure.euclideanHausdorffMeasure n (⋃ i, B i ∩ data.zeroFibre) :=
      congrArg (Measure.euclideanHausdorffMeasure n) hunion.symm
    _ = ∑' i, Measure.euclideanHausdorffMeasure n (B i ∩ data.zeroFibre) :=
      measure_iUnion hdisjointZero hBzero

/-- The preceding reassembly atom with independently supplied local area
identities. -/
theorem euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_local_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (n : ℕ) (B : ℕ → Set (NSRSAmbient d)) (localArea : ℕ → ℝ≥0∞)
    (hB : ∀ i, MeasurableSet (B i))
    (hdisjoint : Pairwise (Function.onFun Disjoint B))
    (hcover : data.zeroFibre ⊆ ⋃ i, B i)
    (hlocal_area : ∀ i,
      Measure.euclideanHausdorffMeasure n (B i ∩ data.zeroFibre) = localArea i) :
    Measure.euclideanHausdorffMeasure n data.zeroFibre = ∑' i, localArea i := by
  rw [euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_cells
    data n B hB hdisjoint hcover]
  simp_rw [hlocal_area]

/-- A dependent actual-slice form: each refined zero-fibre cell has an exact
actual-slice image and its normal-Gram area identity.  The conclusion remains
only a literal zero-fibre Hausdorff identity. -/
theorem euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_actualSlice_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (n : ℕ) (x : ℕ → NSRSAmbient d)
    (cell : (i : ℕ) →
      Set ((fderiv ℝ (derivativeRangeResidual data.forward (x i)) (x i)).toLinearMap.ker))
    (B : ℕ → Set (NSRSAmbient d)) (localArea : ℕ → ℝ≥0∞)
    (hB : ∀ i, MeasurableSet (B i))
    (hdisjoint : Pairwise (Function.onFun Disjoint B))
    (hcover : data.zeroFibre ⊆ ⋃ i, B i)
    (himage : ∀ i, actualZeroSlice data hclean (x i) '' cell i = B i ∩ data.zeroFibre)
    (hlocal_area : ∀ i,
      Measure.euclideanHausdorffMeasure n (actualZeroSlice data hclean (x i) '' cell i) =
        localArea i) :
    Measure.euclideanHausdorffMeasure n data.zeroFibre = ∑' i, localArea i := by
  apply euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_local_area
    data n B localArea hB hdisjoint hcover
  intro i
  rw [← himage i]
  exact hlocal_area i

/-- The ambient-ball local certificate and the Lindelöf/disjointification
layer compose all the way to a countable zero-fibre area identity.  The
allocated ambient sets are first intersected with `zeroFibre`; only these
restricted Borel cells are represented as actual-slice images.  A common
Hausdorff dimension `n` is an explicit input and is not inferred from the
countable cover. -/
theorem exists_refined_actualSlice_zeroFibre_area_assembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (hdim : ∀ z : data.zeroFibre,
      Module.finrank ℝ
        (fderiv ℝ (derivativeRangeResidual data.forward (z : NSRSAmbient d))
          (z : NSRSAmbient d)).toLinearMap.ker = n) :
    ∃ commonWindow : data.zeroFibre → Set (NSRSAmbient d),
      (∀ z, IsOpen (commonWindow z)) ∧
      (∀ z, (z : NSRSAmbient d) ∈ commonWindow z) ∧
      ∃ centers : ℕ → data.zeroFibre,
        let U : ℕ → Set (NSRSAmbient d) := fun i =>
          refinedSourceWindowNeighborhood data hclean howner commonWindow (centers i)
        (∀ i, MeasurableSet (disjointifyCover U i)) ∧
        Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
        data.zeroFibre ⊆ ⋃ i, disjointifyCover U i ∧
        ∃ cell : (i : ℕ) →
          Set ((fderiv ℝ (derivativeRangeResidual data.forward (centers i)) (centers i)).toLinearMap.ker),
          (∀ i, MeasurableSet (cell i)) ∧
          (∀ i, actualZeroSlice data hclean (centers i) '' cell i =
            disjointifyCover U i ∩ data.zeroFibre) ∧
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
  let commonWindow : data.zeroFibre → Set (NSRSAmbient d) :=
    fun z => Metric.ball (z : NSRSAmbient d) (ε z)
  have hopen : ∀ z, IsOpen (commonWindow z) := fun z => Metric.isOpen_ball
  have hmem : ∀ z, (z : NSRSAmbient d) ∈ commonWindow z := by
    intro z
    exact Metric.mem_ball_self (hε z)
  obtain ⟨centers, hopenU, hD, hdisjoint, hcover, hsub⟩ :=
    exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
      data hclean howner commonWindow hopen hmem hne
  let U : ℕ → Set (NSRSAmbient d) := fun i =>
    refinedSourceWindowNeighborhood data hclean howner commonWindow (centers i)
  have hBzero : ∀ i, MeasurableSet (disjointifyCover U i ∩ data.zeroFibre) := by
    intro i
    refine (hD i).inter ?_
    rw [data.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun beta => data.stratum_measurable beta
  choose cell hcellmeas hcellbound hcellcoord hback hfwd harea using fun i =>
    hlocal (centers i) (disjointifyCover U i ∩ data.zeroFibre) (hBzero i) (by
      intro y hy
      have hyU : y ∈ U i := hsub i hy.1
      exact ⟨hyU.2, hy.2⟩)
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
  refine ⟨commonWindow, hopen, hmem, centers, ?_, ?_, ?_, cell, hcellmeas, himage, ?_⟩
  · simpa only [U] using hD
  · simpa only [U] using hdisjoint
  · simpa only [U] using hcover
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
    simpa only [hdim (centers i)] using (harea i).2

end
end VPSP.P2NSRSCountableTangentBallAreaReassembly20260921

#print axioms VPSP.P2NSRSCountableTangentBallAreaReassembly20260921.euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_cells
#print axioms VPSP.P2NSRSCountableTangentBallAreaReassembly20260921.euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_local_area
#print axioms VPSP.P2NSRSCountableTangentBallAreaReassembly20260921.euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_actualSlice_area
#print axioms VPSP.P2NSRSCountableTangentBallAreaReassembly20260921.exists_refined_actualSlice_zeroFibre_area_assembly
