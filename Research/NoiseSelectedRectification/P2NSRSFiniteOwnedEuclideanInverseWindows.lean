import Research.NoiseSelectedRectification.P2NSRSEuclideanProductOwnership

/-!
# Finite common radii for owned Euclidean inverse-chart windows

Each NSR-S local inverse chart has a dependent range--kernel coordinate
space, so different centres do not literally share one coordinate *set*.
What the current APIs do derive for a finite head is one positive scalar
radius that is valid in every individual chart's own Euclidean coordinate
space.  This is the strongest common-window statement available without a
transition-map, a normal-bundle trivialisation, or an ambient allocation.

In particular, the result does not identify two inverse charts on an
ambient overlap, and it supplies neither saturated physical cells nor a
redistribution witness.
-/

namespace VPSP.P2NSRSFiniteOwnedEuclideanInverseWindows

open Metric
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanProductOwnership

noncomputable section

/-- A nonempty finite family of literal NSR-S stratum centres has a derived
positive scalar radius valid in every member's own Euclidean inverse-chart
coordinate space.  On each resulting ball the strict local inverse agrees
with the owned IFT inverse and the zero normal-coordinate slice recognizes
the labelled literal stratum. -/
theorem exists_common_pos_radius_owned_euclideanLocalInverseBalls
    {d m : ℕ} {ι κ : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (centres : κ → NSRSAmbient d) (labels : κ → ι)
    (hcentre : ∀ i, centres i ∈ data.stratum (labels i))
    (head : Finset κ) (hhead : head.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ∈ head,
      let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
      let q0 := euclideanRankSelectedProductCoordinate data.forward hf
        (centres i) (centres i)
      let U := Metric.ball q0 r
      U ⊆ (euclideanRankSelectedProductChart data.forward hf (centres i)).target ∧
      ∀ q ∈ U,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward hf
          (centres i) q =
          (euclideanRankSelectedProductChart data.forward hf (centres i)).symm q ∧
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf
          (centres i) q ∈ data.stratum (labels i) ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward (centres i))
            (data.forward (centres i))) := by
  choose radius hradius hwindow using fun i =>
    exists_owned_euclideanLocalInverseBall data hclean howner (labels i) (hcentre i)
  let r : ℝ := head.inf' hhead radius
  refine ⟨r, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff _).mpr fun i _hi => hradius i
  · intro i hi
    have hle : r ≤ radius i := Finset.inf'_le _ hi
    intro hf q0 U
    have hw := hwindow i
    dsimp only at hw
    constructor
    · intro q hq
      exact hw.1 (Metric.mem_ball.mpr
        (lt_of_lt_of_le (Metric.mem_ball.mp hq) hle))
    · intro q hq
      exact hw.2 q (Metric.mem_ball.mpr
        (lt_of_lt_of_le (Metric.mem_ball.mp hq) hle))

end

end VPSP.P2NSRSFiniteOwnedEuclideanInverseWindows

#print axioms VPSP.P2NSRSFiniteOwnedEuclideanInverseWindows.exists_common_pos_radius_owned_euclideanLocalInverseBalls
