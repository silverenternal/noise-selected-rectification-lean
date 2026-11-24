import Research.NoiseSelectedRectification.P2NSRSRefinedCommonNormalRankAreaAssembly20260921

/-!
# Parameterized refined zero-fibre area assembly

The original refined assembly selects its own ambient windows.  This atom
accepts a caller-supplied open, centre-containing window family and shrinks it
by the independently certified local slice balls.  The resulting countable
cells therefore retain literal image containment in the caller's windows.
It is an area/reassembly statement only: it supplies no canonical allocation,
charge, tube, or density conclusion.
-/

namespace VPSP.P2NSRSParameterizedCommonWindowAreaAssembly20260923

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.G1_2AmbientBallRestrictedLocalActualSection20260921
open VPSP.P2NSRSCountableTangentBallAreaReassembly20260921
open VPSP.P2NSRSZeroFibreKernelRankPartition20260921
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921

noncomputable section

/-- A supplied ambient-open family can be retained through the local-section
and countable disjointification construction.  Each returned actual slice is
contained in the caller-selected window at its own selected centre. -/
theorem exists_parameterized_actualSlice_zeroFibre_area_assembly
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
  refine ⟨centers, disjointifyCover U, cell, hD, hdisjoint, hcover,
    hcellmeas, hcontinuous, himage, hfloor, ?_⟩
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

/-- The parameterized constructor specialized to a fibre-wide common normal
rank. -/
theorem exists_parameterized_actualSlice_zeroFibre_area_assembly_of_common_normalRank
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) (q : ℕ)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (hopen : ∀ z, IsOpen (commonWindow z))
    (hmem : ∀ z, (z : NSRSAmbient d) ∈ commonWindow z)
    (hrank : ∀ z : data.zeroFibre, data.normalRank (z : NSRSAmbient d) = q) :
    ∃ n : ℕ, ∃ centers : ℕ → data.zeroFibre,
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
        Measure.euclideanHausdorffMeasure n data.zeroFibre = ∑' i,
          ∫⁻ t in cell i, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean (centers i)
              ((euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (centers i) (centers i)).fst, t))) ∂
                (Measure.euclideanHausdorffMeasure n) := by
  obtain ⟨n, hdim⟩ := exists_common_tangentKer_dimension_of_common_normalRank
    data hclean hne q hrank
  exact ⟨n, exists_parameterized_actualSlice_zeroFibre_area_assembly data hclean howner
    hne n commonWindow hopen hmem hdim⟩

end
end VPSP.P2NSRSParameterizedCommonWindowAreaAssembly20260923

#print axioms VPSP.P2NSRSParameterizedCommonWindowAreaAssembly20260923.exists_parameterized_actualSlice_zeroFibre_area_assembly
#print axioms VPSP.P2NSRSParameterizedCommonWindowAreaAssembly20260923.exists_parameterized_actualSlice_zeroFibre_area_assembly_of_common_normalRank
