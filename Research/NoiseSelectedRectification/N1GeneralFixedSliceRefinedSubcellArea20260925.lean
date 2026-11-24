import Research.NoiseSelectedRectification.N1GeneralFixedSliceAreaKernelAudit20260925
import Research.NoiseSelectedRectification.G1_2ZeroFibreAnchoredSliceAllocation20260923
import Research.NoiseSelectedRectification.P2NSRSCountableTangentBallAreaReassembly20260921

/-!
# General N1 area transport to refined tangent subcells

The compact actual-slice certificate is shrunk once against the existing
all-measurable-subcells area radius.  This yields one ball on which every
Borel tangent subset inherits the full immersion certificate and exact area
identity.  A second theorem plugs these identities into the existing anchored
disjoint zero-fibre allocation.
-/

namespace VPSP.N1GeneralFixedSliceRefinedSubcellArea20260925

open Filter MeasureTheory Set Metric Topology
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.N1GeneralFixedSliceAreaKernelAudit20260925
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.P2NSRSCountableTangentBallAreaReassembly20260921

noncomputable section

/-- The literal compact actual-zero-slice certificate is stable under every
measurable refinement of one common positive closed tangent ball. -/
theorem exists_actualZeroSlice_all_measurable_subcells_area_certificate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0,
      IsCompact (closedBall p0.snd r) ∧
      MeasurableSet (closedBall p0.snd r) ∧
      ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
        ContinuousOn (actualZeroSlice data hclean x) cell ∧
        InjOn (actualZeroSlice data hclean x) cell ∧
        (∀ t ∈ cell, HasStrictFDerivAt (actualZeroSlice data hclean x)
          (fderiv ℝ (actualZeroSlice data hclean x) t) t) ∧
        (∀ t ∈ cell, Function.Injective
          (fderiv ℝ (actualZeroSlice data hclean x) t)) ∧
        (∀ t ∈ cell, actualZeroSlice data hclean x t ∈ data.stratum alpha) ∧
        Measure.euclideanHausdorffMeasure n
            (actualZeroSlice data hclean x '' cell) =
          ∫⁻ t in cell, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
            ∂(Measure.euclideanHausdorffMeasure n) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨rC, hrC, hcompactC, _, hcontC, hinjC, hstrictC, hinjDC, hownedC, _⟩ :=
    exists_actualZeroSlice_compact_cell_area_certificate
      data hclean howner alpha hx
  obtain ⟨rA, hrA, _, hareaA⟩ := exists_owned_actualZeroSlice_area_formula
    data hclean x howner alpha hx
  let r := min rC rA
  have hr : 0 < r := lt_min hrC hrA
  have hsubC : closedBall p0.snd r ⊆ closedBall p0.snd rC :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hsubA : closedBall p0.snd r ⊆ closedBall p0.snd rA :=
    closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨r, hr, isCompact_closedBall _ _, isClosed_closedBall.measurableSet, ?_⟩
  intro cell hcell hmeas
  have hcellC : cell ⊆ closedBall p0.snd rC := hcell.trans hsubC
  have hcellA : cell ⊆ closedBall p0.snd rA := hcell.trans hsubA
  obtain ⟨hownedA, harea⟩ := hareaA cell hcellA hmeas
  exact ⟨hcontC.mono hcellC, hinjC.mono hcellC,
    fun t ht => hstrictC t (hcellC ht),
    fun t ht => hinjDC t (hcellC ht), hownedA, harea⟩

/-- The existing ownership-refined anchored allocation reassembles the new
subcell identities exactly once its returned tangent cells are known to lie
in the corresponding certified balls.  All other global requirements are
already fields of the allocation object. -/
theorem exists_anchoredAllocation_refined_subcell_area_assembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (A : ZeroFibreAnchoredSliceAllocation data hclean)
    (n : ℕ)
    (hdim : ∀ i, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (A.center i : NSRSAmbient d))
        (A.center i : NSRSAmbient d)).toLinearMap.ker = n) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ((∀ i, A.tangentCell i ⊆ closedBall
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (A.center i : NSRSAmbient d)
            (A.center i : NSRSAmbient d)).snd (r i)) →
        Measure.euclideanHausdorffMeasure n data.zeroFibre = ∑' i,
          ∫⁻ t in A.tangentCell i, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean
              (A.center i : NSRSAmbient d)
              ((euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (A.center i : NSRSAmbient d)
                  (A.center i : NSRSAmbient d)).fst, t)))
            ∂(Measure.euclideanHausdorffMeasure n)) := by
  classical
  have hstratum : ∀ i, ∃ alpha : ι,
      (A.center i : NSRSAmbient d) ∈ data.stratum alpha := by
    intro i
    have hi : (A.center i : NSRSAmbient d) ∈ ⋃ alpha, data.stratum alpha := by
      rw [← data.zeroFibre_eq_iUnion]
      exact (A.center i).property
    exact Set.mem_iUnion.mp hi
  choose alpha halpha using hstratum
  choose r hr _ _ hlocal using fun i =>
    exists_actualZeroSlice_all_measurable_subcells_area_certificate
      data hclean howner (alpha i) (halpha i)
  refine ⟨r, hr, ?_⟩
  intro hbound
  apply euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_actualSlice_area
    data hclean n (fun i => (A.center i : NSRSAmbient d)) A.tangentCell
      A.ambientCell (fun i =>
        ∫⁻ t in A.tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean
            (A.center i : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (A.center i : NSRSAmbient d)
                (A.center i : NSRSAmbient d)).fst, t)))
          ∂(Measure.euclideanHausdorffMeasure n))
  · exact A.ambient_measurable
  · exact A.ambient_pairwise_disjoint
  · exact A.zeroFibre_covered
  · exact A.slice_image_eq
  · intro i
    simpa only [hdim i] using
      (hlocal i (A.tangentCell i) (hbound i) (A.tangent_measurable i)).2.2.2.2.2

#print axioms exists_actualZeroSlice_all_measurable_subcells_area_certificate
#print axioms exists_anchoredAllocation_refined_subcell_area_assembly

end
end VPSP.N1GeneralFixedSliceRefinedSubcellArea20260925
