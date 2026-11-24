import Research.NoiseSelectedRectification.P2NSRSFixedSourceTangentBallBorelArea

/-!
# Finite reassembly of certified tangent-ball areas

This is a finite bookkeeping theorem.  It reassembles only a family of Borel
ambient pieces which are supplied with pairwise disjointness and individual
local area certificates.  It does not derive those certificates from an
allocation, nor cover a whole fibre.
-/

namespace VPSP.P2NSRSFiniteTangentBallAreaReassembly

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2ActualTangentSliceArea
open VPSP.P1ProjectedDerivativeRankChart
open scoped ENNReal BigOperators

noncomputable section

/-- A finite pairwise-disjoint Borel family has exactly the sum of its
Euclidean-Hausdorff masses.  This is the sole reassembly step used below. -/
theorem euclideanHausdorffMeasure_iUnion_fin_eq_sum
    {X I : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype I] [Countable I]
    (n : ℕ) (B : I → Set X)
    (hB : ∀ i, MeasurableSet (B i))
    (hdisjoint : Pairwise (Function.onFun Disjoint B)) :
    Measure.euclideanHausdorffMeasure n (⋃ i, B i) =
      ∑ i, Measure.euclideanHausdorffMeasure n (B i) := by
  rw [measure_iUnion hdisjoint hB, tsum_fintype]

/-- Finite exact reassembly after independently certifying each Borel ambient
piece by a local tangent-ball construction.  `local_area` is intentionally an
explicit premise: the preceding fixed-source tangent-ball bridge supplies it
for each certified piece, while this theorem supplies only the finite,
pairwise-disjoint sum. -/
theorem euclideanHausdorffMeasure_iUnion_fin_eq_sum_of_local_area
    {X I : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype I] [Countable I]
    (n : ℕ) (B : I → Set X) (localArea : I → ℝ≥0∞)
    (hB : ∀ i, MeasurableSet (B i))
    (hdisjoint : Pairwise (Function.onFun Disjoint B))
    (hlocal_area : ∀ i,
      Measure.euclideanHausdorffMeasure n (B i) = localArea i) :
    Measure.euclideanHausdorffMeasure n (⋃ i, B i) = ∑ i, localArea i := by
  rw [euclideanHausdorffMeasure_iUnion_fin_eq_sum n B hB hdisjoint]
  exact Finset.sum_congr rfl fun i _ => hlocal_area i

/-- A formulation which retains the actual image name used by the local
fixed-source bridge.  Every `B i` is an exact actual-slice image of the
supplied Borel tangent cell; the Borel, image, and local area certificates
remain separate hypotheses, so no allocation or global-fibre conclusion is
silently introduced. -/
theorem finite_actualSlice_tangentCell_area_reassembly
    {d m : ℕ} {ι I : Type*} [Countable ι] [Fintype I] [Countable I]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (n : ℕ) (x : I → NSRSAmbient d)
    (cell : (i : I) →
      Set ((fderiv ℝ (derivativeRangeResidual data.forward (x i)) (x i)).toLinearMap.ker))
    (B : I → Set (NSRSAmbient d))
    (localArea : I → ℝ≥0∞)
    (hB : ∀ i, MeasurableSet (B i))
    (hdisjoint : Pairwise (Function.onFun Disjoint B))
    (himage : ∀ i, actualZeroSlice data hclean (x i) '' cell i = B i)
    (hlocal_area : ∀ i,
      Measure.euclideanHausdorffMeasure n
        (actualZeroSlice data hclean (x i) '' cell i) = localArea i) :
    Measure.euclideanHausdorffMeasure n (⋃ i, B i) = ∑ i, localArea i := by
  apply euclideanHausdorffMeasure_iUnion_fin_eq_sum_of_local_area n B localArea hB hdisjoint
  intro i
  rw [← himage i]
  exact hlocal_area i

end
end VPSP.P2NSRSFiniteTangentBallAreaReassembly

#print axioms VPSP.P2NSRSFiniteTangentBallAreaReassembly.euclideanHausdorffMeasure_iUnion_fin_eq_sum
#print axioms VPSP.P2NSRSFiniteTangentBallAreaReassembly.euclideanHausdorffMeasure_iUnion_fin_eq_sum_of_local_area
#print axioms VPSP.P2NSRSFiniteTangentBallAreaReassembly.finite_actualSlice_tangentCell_area_reassembly
