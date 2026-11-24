import Research.NoiseSelectedRectification.G1_2AmbientBallRestrictedLocalActualSection20260921
import Research.NoiseSelectedRectification.P2NSRSNormalRankBorelPartition20260921

/-!
# Countable local-area reassembly on a Borel literal subfibre

This is the rank-stratified replacement for a common-dimension whole-fibre
assembly.  Given a Borel `S` contained in the literal zero fibre and a common
tangent dimension on `S`, it performs the local-ball, Lindelöf,
disjointification, slice-realization, and Hausdorff-area reassembly entirely
on `S`.  Its centres never leave `S`.
-/

namespace VPSP.P2NSRSBorelSubfibreTangentBallAreaAssembly20260921

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSGlobalPhysicalCover
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AmbientBallRestrictedLocalActualSection20260921
open VPSP.P2NSRSNormalRankBorelPartition20260921

noncomputable section

set_option maxHeartbeats 800000

/-- A literal subfibre has one intrinsic tangent Hausdorff dimension. -/
def HasCommonTangentKerDimension {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (S : Set (NSRSAmbient d)) (n : ℕ) : Prop :=
  ∀ z : S, Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward (z : NSRSAmbient d))
      (z : NSRSAmbient d)).toLinearMap.ker = n

/-- Each nonempty Borel normal-rank piece has a common tangent-kernel
Hausdorff dimension.  This connects the Borel rank partition directly to the
subfibre reassembly interface. -/
theorem exists_commonTangentKerDimension_zeroFibreNormalRankPiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (q : ℕ) (hne : (zeroFibreNormalRankPiece data q).Nonempty) :
    ∃ n, HasCommonTangentKerDimension data (zeroFibreNormalRankPiece data q) n := by
  rcases hne with ⟨z0, hz0⟩
  refine ⟨Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward z0) z0).toLinearMap.ker, ?_⟩
  intro z
  apply finrank_tangentKer_eq_of_equal_normalRank data
    (hclean.1.of_le (by norm_num))
  exact z.property.2.trans hz0.2.symm

private theorem measurableSet_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι] (data : NSRSFibreSkeleton d m ι) :
    MeasurableSet data.zeroFibre := by
  rw [NSRSFibreSkeleton.zeroFibre_eq_iUnion]
  exact MeasurableSet.iUnion fun alpha => data.stratum_measurable alpha

/-- A Borel disjoint ambient cover reassembles the Hausdorff mass of an
arbitrary Borel subfibre, not just of the whole literal fibre. -/
theorem euclideanHausdorffMeasure_subfibre_eq_tsum_of_refined_cells
    {d : ℕ}
    (S : Set (NSRSAmbient d)) (n : ℕ) (B : ℕ → Set (NSRSAmbient d))
    (hS : MeasurableSet S) (hB : ∀ i, MeasurableSet (B i))
    (hdisjoint : Pairwise (Function.onFun Disjoint B)) (hcover : S ⊆ ⋃ i, B i) :
    Measure.euclideanHausdorffMeasure n S =
      ∑' i, Measure.euclideanHausdorffMeasure n (B i ∩ S) := by
  have hBS : ∀ i, MeasurableSet (B i ∩ S) := fun i => (hB i).inter hS
  have hdisjointS : Pairwise (Function.onFun Disjoint fun i => B i ∩ S) := by
    intro i j hij
    exact (hdisjoint hij).mono inter_subset_left inter_subset_left
  have hunion : (⋃ i, B i ∩ S) = S := by
    apply Subset.antisymm
    · exact iUnion_subset fun i => inter_subset_right
    · intro z hz
      rcases Set.mem_iUnion.mp (hcover hz) with ⟨i, hzi⟩
      exact Set.mem_iUnion.mpr ⟨i, ⟨hzi, hz⟩⟩
  calc
    Measure.euclideanHausdorffMeasure n S =
        Measure.euclideanHausdorffMeasure n (⋃ i, B i ∩ S) :=
      congrArg (Measure.euclideanHausdorffMeasure n) hunion.symm
    _ = ∑' i, Measure.euclideanHausdorffMeasure n (B i ∩ S) :=
      measure_iUnion hdisjointS hBS

/-- A Borel literal subfibre with common tangent dimension has a countable
ambient-ball actual-slice area reassembly. -/
theorem exists_borelSubfibre_actualSlice_area_assembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (S : Set (NSRSAmbient d)) (hS : MeasurableSet S) (hSzero : S ⊆ data.zeroFibre)
    (hne : S.Nonempty) (n : ℕ)
    (hdim : ∀ z : S, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (z : NSRSAmbient d))
        (z : NSRSAmbient d)).toLinearMap.ker = n) :
    ∃ centers : ℕ → S, ∃ U : ℕ → Set (NSRSAmbient d),
      (∀ i, MeasurableSet (disjointifyCover U i)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
      S ⊆ ⋃ i, disjointifyCover U i ∧
      ∃ cell : (i : ℕ) → Set
        ((fderiv ℝ (derivativeRangeResidual data.forward (centers i : NSRSAmbient d))
          (centers i : NSRSAmbient d)).toLinearMap.ker),
        (∀ i, MeasurableSet (cell i)) ∧
        (∀ i, actualZeroSlice data hclean (centers i : NSRSAmbient d) '' cell i =
          disjointifyCover U i ∩ S) ∧
        Measure.euclideanHausdorffMeasure n S = ∑' i,
          ∫⁻ t in cell i, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean (centers i : NSRSAmbient d)
              ((euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (centers i : NSRSAmbient d)
                (centers i : NSRSAmbient d)).fst, t))) ∂
              (Measure.euclideanHausdorffMeasure n) := by
  classical
  -- Select one local ambient-ball certificate at every point of `S`.
  have hstratum : ∀ z : S, ∃ alpha : ι, (z : NSRSAmbient d) ∈ data.stratum alpha := by
    intro z
    have hz : (z : NSRSAmbient d) ∈ ⋃ alpha, data.stratum alpha := by
      rw [← data.zeroFibre_eq_iUnion]
      exact hSzero z.property
    exact Set.mem_iUnion.mp hz
  choose alpha halpha using hstratum
  choose r s ε hr hs hε hcompact hC htarget hball hlocal using fun z : S =>
    exists_owned_ambient_ball_restricted_local_section_graph_area
      data hclean howner (alpha z) (halpha z)
  let U : S → Set (NSRSAmbient d) := fun z =>
    zeroFibreCanonicalSource data hclean howner ⟨(z : NSRSAmbient d), hSzero z.property⟩ ∩
      Metric.ball (z : NSRSAmbient d) (ε z)
  have hopenU : ∀ z : S, IsOpen (U z) := by
    intro z
    exact (zeroFibreCanonicalSource_isOpen data hclean howner _).inter Metric.isOpen_ball
  have hmemU : ∀ z : S, (z : NSRSAmbient d) ∈ U z := by
    intro z
    exact ⟨mem_zeroFibreCanonicalSource data hclean howner _, Metric.mem_ball_self (hε z)⟩
  obtain ⟨C, hCcount, hcoverC⟩ : ∃ C : Set S, C.Countable ∧
      S ⊆ ⋃ z ∈ C, U z := by
    apply (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    · intro z
      exact hopenU z
    · intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hmemU ⟨z, hz⟩⟩
  have hCne : C.Nonempty := by
    rcases hne with ⟨z, hz⟩
    rcases Set.mem_iUnion.mp (hcoverC hz) with ⟨c, hc⟩
    rcases Set.mem_iUnion.mp hc with ⟨hcC, _⟩
    exact ⟨c, hcC⟩
  rcases hCcount.exists_surjective hCne with ⟨f, hsurj⟩
  let centers : ℕ → S := fun i => f i
  let V : ℕ → Set (NSRSAmbient d) := fun i => U (centers i)
  have hVopen : ∀ i, IsOpen (V i) := fun i => hopenU (centers i)
  have hD : ∀ i, MeasurableSet (disjointifyCover V i) := by
    intro i
    apply measurableSet_disjointifyCover
    intro k
    exact (hVopen k).measurableSet
  have hcover : S ⊆ ⋃ i, disjointifyCover V i := by
    intro z hz
    rcases Set.mem_iUnion.mp (hcoverC hz) with ⟨c, hc⟩
    rcases Set.mem_iUnion.mp hc with ⟨hcC, hzc⟩
    obtain ⟨i, hi⟩ := hsurj ⟨c, hcC⟩
    have hcenter : centers i = c := by
      simpa only [centers] using congrArg Subtype.val hi
    have hzV : z ∈ V i := by simpa [V, hcenter] using hzc
    rw [iUnion_disjointifyCover_eq]
    exact Set.mem_iUnion.mpr ⟨i, hzV⟩
  have hBsub : ∀ i, disjointifyCover V i ∩ S ⊆
      Metric.ball (centers i : NSRSAmbient d) (ε (centers i)) ∩ data.zeroFibre := by
    intro i y hy
    have hyV : y ∈ V i := hy.1.1
    exact ⟨hyV.2, hSzero hy.2⟩
  choose cell hcellmeas hcellbound hcellcoord hback hfwd harea using fun i =>
    hlocal (centers i) (disjointifyCover V i ∩ S)
      ((hD i).inter hS) (hBsub i)
  have himage : ∀ i, actualZeroSlice data hclean (centers i : NSRSAmbient d) '' cell i =
      disjointifyCover V i ∩ S := by
    intro i
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hfwd i t ht
    · intro hy
      rcases hback i y hy with ⟨t, ht, hty⟩
      exact ⟨t, ht, hty⟩
  refine ⟨centers, V, hD, pairwiseDisjoint_disjointifyCover V, hcover, cell, hcellmeas, himage, ?_⟩
  rw [euclideanHausdorffMeasure_subfibre_eq_tsum_of_refined_cells S n
    (disjointifyCover V) hS hD (pairwiseDisjoint_disjointifyCover V) hcover]
  apply tsum_congr
  intro i
  rw [← himage i]
  simpa only [hdim (centers i)] using (harea i).2

end
end VPSP.P2NSRSBorelSubfibreTangentBallAreaAssembly20260921

#print axioms VPSP.P2NSRSBorelSubfibreTangentBallAreaAssembly20260921.exists_commonTangentKerDimension_zeroFibreNormalRankPiece
#print axioms VPSP.P2NSRSBorelSubfibreTangentBallAreaAssembly20260921.euclideanHausdorffMeasure_subfibre_eq_tsum_of_refined_cells
#print axioms VPSP.P2NSRSBorelSubfibreTangentBallAreaAssembly20260921.exists_borelSubfibre_actualSlice_area_assembly
