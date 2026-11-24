import Research.NoiseSelectedRectification.N1GeneralFixedSliceAreaKernelAudit20260925
import Research.NoiseSelectedRectification.G2_1RefinedZeroFibreGenericAreaAssembly20260921

/-!
# Countable composition of general N1 compact slice certificates

This file composes the literal compact-ball certificate with the generic
countable Hausdorff assembler.  The local construction supplies every
analytic and ownership condition.  Pairwise disjointness and coverage of the
whole zero fibre remain explicit global geometric hypotheses.
-/

namespace VPSP.N1GeneralFixedSliceCountableAreaComposition20260925

open Filter MeasureTheory Set Metric Topology
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.N1GeneralFixedSliceAreaKernelAudit20260925
open VPSP.G2_1RefinedZeroFibreGenericAreaAssembly20260921

noncomputable section

/-- A countable family of owned general-N1 centres admits certified compact
actual-slice balls.  If those literal images are pairwise disjoint and cover
the zero fibre, their checked normal-Gram area formula reassembles exactly.
The common dimension hypothesis is the precise typing condition required to
use one Hausdorff measure in the ambient countable sum. -/
theorem exists_countable_actualZeroSlice_compactBall_area_assembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ℕ → ι) (x : ∀ i, data.stratum (alpha i))
    (n : ℕ)
    (hdim : ∀ i, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
        (x i : NSRSAmbient d)).toLinearMap.ker = n) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      (∀ i,
        let p0 := euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d) (x i : NSRSAmbient d)
        IsCompact (closedBall p0.snd (r i)) ∧
        MeasurableSet (closedBall p0.snd (r i)) ∧
        ContinuousOn (actualZeroSlice data hclean (x i : NSRSAmbient d))
          (closedBall p0.snd (r i)) ∧
        InjOn (actualZeroSlice data hclean (x i : NSRSAmbient d))
          (closedBall p0.snd (r i)) ∧
        (∀ t ∈ closedBall p0.snd (r i),
          HasStrictFDerivAt (actualZeroSlice data hclean (x i : NSRSAmbient d))
            (fderiv ℝ (actualZeroSlice data hclean (x i : NSRSAmbient d)) t) t) ∧
        (∀ t ∈ closedBall p0.snd (r i), Function.Injective
          (fderiv ℝ (actualZeroSlice data hclean (x i : NSRSAmbient d)) t)) ∧
        (∀ t ∈ closedBall p0.snd (r i),
          actualZeroSlice data hclean (x i : NSRSAmbient d) t ∈ data.stratum (alpha i))) ∧
      (Pairwise (Function.onFun Disjoint (fun i =>
          actualZeroSlice data hclean (x i : NSRSAmbient d) ''
            closedBall
              (euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
                  (x i : NSRSAmbient d)).snd (r i))) →
        data.zeroFibre ⊆ ⋃ i,
          actualZeroSlice data hclean (x i : NSRSAmbient d) ''
            closedBall
              (euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
                  (x i : NSRSAmbient d)).snd (r i) →
        Measure.euclideanHausdorffMeasure n data.zeroFibre = ∑' i,
          ∫⁻ t in closedBall
              (euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
                  (x i : NSRSAmbient d)).snd (r i),
            ENNReal.ofReal
              (normalGramFactor (actualTangentMap data hclean
                (x i : NSRSAmbient d)
                ((euclideanRankSelectedProductCoordinate data.forward
                  (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
                    (x i : NSRSAmbient d)).fst, t)))
            ∂(Measure.euclideanHausdorffMeasure n)) := by
  choose r hr hcompact hmeas hcont hinj hstrict hinjD howned harea using fun i =>
    exists_actualZeroSlice_compact_cell_area_certificate
      data hclean howner (alpha i) (x i).property
  refine ⟨r, hr, ?_, ?_⟩
  · intro i
    exact ⟨hcompact i, hmeas i, hcont i, hinj i, hstrict i, hinjD i, howned i⟩
  · intro hdisjoint hcover
    let cell : ℕ → Set (NSRSAmbient d) := fun i =>
      actualZeroSlice data hclean (x i : NSRSAmbient d) ''
        closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
              (x i : NSRSAmbient d)).snd (r i)
    let localArea : ℕ → ℝ≥0∞ := fun i =>
      ∫⁻ t in closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
              (x i : NSRSAmbient d)).snd (r i),
        ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x i : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
                (x i : NSRSAmbient d)).fst, t)))
        ∂(Measure.euclideanHausdorffMeasure n)
    apply euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_cells
      data n cell localArea
    · intro i
      exact ((hcompact i).image_of_continuousOn (hcont i)).measurableSet
    · exact hdisjoint
    · intro i y hy
      rcases hy with ⟨t, ht, rfl⟩
      exact sub_eq_zero.mpr
        (forward_eq_target_of_mem_stratum data (alpha i) (howned i t ht))
    · exact hcover
    · intro i
      simpa only [cell, localArea, hdim i] using harea i

#print axioms exists_countable_actualZeroSlice_compactBall_area_assembly

end
end VPSP.N1GeneralFixedSliceCountableAreaComposition20260925
