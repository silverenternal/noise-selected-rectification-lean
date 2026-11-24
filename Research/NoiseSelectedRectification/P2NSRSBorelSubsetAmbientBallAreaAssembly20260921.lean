import Research.NoiseSelectedRectification.G1_2AmbientBallRestrictedLocalActualSection20260921
import Research.NoiseSelectedRectification.G2_1RefinedZeroFibreGenericAreaAssembly20260921

/-!
# Parameterized ambient-ball area assembly on a Borel zero-fibre subset

The centre family is deliberately an explicit input.  In particular, a
Lindelöf construction for a rank stratum must select its centres *from that
stratum*: a cover of the larger zero fibre can have centres of another rank.
Once such a subset-centred Borel disjoint cover has been produced, this module
turns the ambient-ball local certificates into one exact Hausdorff-area sum.
-/

namespace VPSP.P2NSRSBorelSubsetAmbientBallAreaAssembly20260921

open MeasureTheory Set Metric Topology
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.G1_2AmbientBallRestrictedLocalActualSection20260921
open VPSP.G2_1RefinedZeroFibreGenericAreaAssembly20260921

noncomputable section

/-- A supplied subset-centred Lindelöf allocation has an exact normal-Gram
area sum.  `ambientCell i` may contain off-fibre points; only its Borel
restriction `ambientCell i ∩ S` is represented by the actual zero slice.
The rank condition is imposed only on `S`, and centres are explicitly required
to lie in `S`, which is the exact hypothesis needed to specialize each local
area formula to `H^n`.

The final `hlocal` is precisely the output interface of
`exists_owned_ambient_ball_restricted_local_section_graph_area`, together with
the statement that the allocated restriction lies in its certified ball. -/
theorem exists_borelSubset_actualSlice_area_assembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (S : Set (NSRSAmbient d)) (hSmeas : MeasurableSet S)
    (hSzero : S ⊆ data.zeroFibre) (n : ℕ)
    (hdim : ∀ z ∈ S, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward z) z).toLinearMap.ker = n)
    (ambientCell : ℕ → Set (NSRSAmbient d))
    (hcell : ∀ i, MeasurableSet (ambientCell i))
    (hdisjoint : Pairwise (Function.onFun Disjoint ambientCell))
    (hcover : S ⊆ ⋃ i, ambientCell i)
    (centers : ℕ → NSRSAmbient d)
    (hcenter : ∀ i, centers i ∈ S)
    (hlocal : ∀ i, ∃ ε : ℝ, 0 < ε ∧
      ambientCell i ∩ S ⊆ Metric.ball (centers i) ε ∧
      ∀ B' : Set (NSRSAmbient d), MeasurableSet B' →
        B' ⊆ Metric.ball (centers i) ε ∩ data.zeroFibre →
        ∃ cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward (centers i))
          (centers i)).toLinearMap.ker),
          MeasurableSet cell ∧
          (∀ y ∈ B', ∃ t ∈ cell, actualZeroSlice data hclean (centers i) t = y) ∧
          (∀ t ∈ cell, actualZeroSlice data hclean (centers i) t ∈ B') ∧
          Measure.euclideanHausdorffMeasure
            (Module.finrank ℝ (fderiv ℝ
              (derivativeRangeResidual data.forward (centers i))
              (centers i)).toLinearMap.ker)
              (actualZeroSlice data hclean (centers i) '' cell) =
            ∫⁻ t in cell, ENNReal.ofReal
              (normalGramFactor (actualTangentMap data hclean (centers i)
                ((euclideanRankSelectedProductCoordinate data.forward
                  (hclean.1.of_le (by norm_num)) (centers i) (centers i)).fst, t))) ∂
                (Measure.euclideanHausdorffMeasure
                  (Module.finrank ℝ (fderiv ℝ
                    (derivativeRangeResidual data.forward (centers i))
                    (centers i)).toLinearMap.ker)) ) :
    ∃ cell : (i : ℕ) →
      Set ((fderiv ℝ (derivativeRangeResidual data.forward (centers i))
        (centers i)).toLinearMap.ker),
      (∀ i, MeasurableSet (cell i)) ∧
      (∀ i, actualZeroSlice data hclean (centers i) '' cell i =
        ambientCell i ∩ S) ∧
      Measure.euclideanHausdorffMeasure n S = ∑' i,
        ∫⁻ t in cell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (centers i)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (centers i) (centers i)).fst, t))) ∂
                (Measure.euclideanHausdorffMeasure n) := by
  have hB : ∀ i, MeasurableSet (ambientCell i ∩ S) := fun i =>
    (hcell i).inter hSmeas
  choose ε hε hsubBall hcert using hlocal
  have hsubBallZero : ∀ i, ambientCell i ∩ S ⊆
      Metric.ball (centers i) (ε i) ∩ data.zeroFibre := by
    intro i y hy
    exact ⟨hsubBall i hy, hSzero hy.2⟩
  choose cell hcellmeas hback hfwd harea using fun i =>
    hcert i (ambientCell i ∩ S) (hB i) (hsubBallZero i)
  have himage : ∀ i, actualZeroSlice data hclean (centers i) '' cell i =
      ambientCell i ∩ S := by
    intro i
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hfwd i t ht
    · intro hy
      rcases hback i y hy with ⟨t, ht, hty⟩
      exact ⟨t, ht, hty⟩
  refine ⟨cell, hcellmeas, himage, ?_⟩
  apply measure_eq_tsum_of_borel_disjoint_cover_with_local_area
    (Measure.euclideanHausdorffMeasure n) S (fun i => ambientCell i ∩ S) (fun i =>
      ∫⁻ t in cell i, ENNReal.ofReal
        (normalGramFactor (actualTangentMap data hclean (centers i)
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (centers i) (centers i)).fst, t))) ∂
              (Measure.euclideanHausdorffMeasure n))
  · exact hB
  · intro i j hij
    exact (hdisjoint hij).mono inter_subset_left inter_subset_left
  · intro i
    exact inter_subset_right
  · intro z hz
    rcases Set.mem_iUnion.mp (hcover hz) with ⟨i, hzi⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨hzi, hz⟩⟩
  · intro i
    rw [← himage i]
    simpa only [hdim (centers i) (hcenter i)] using harea i

end
end VPSP.P2NSRSBorelSubsetAmbientBallAreaAssembly20260921

#print axioms VPSP.P2NSRSBorelSubsetAmbientBallAreaAssembly20260921.exists_borelSubset_actualSlice_area_assembly
