import Research.NoiseSelectedRectification.P2ActualTangentSliceArea
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductOwnership

/-!
# Fixed-source common Euclidean/topological inverse window

For one owned source, the Euclidean inverse used by `actualZeroSlice` and
the inverse of the existing topological IFT chart agree on a derived compact
Euclidean window.  The result is deliberately a *germ restriction*: it says
nothing about an arbitrary canonical source or about equality with a whole
zero-fibre restriction.
-/

namespace VPSP.P2NSRSFixedSourceCommonWindow

open Metric Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanProductOwnership
open VPSP.P2ActualTangentSliceArea

noncomputable section

/-- A fixed owned source has one compact Borel Euclidean coordinate window on
which its actual zero slice is literally the zero-normal restriction of the
topological IFT chart inverse.  On this derived window, membership in the
owned literal stratum is recognized by the frozen range coordinate.

This does not put an arbitrary Borel subset of a canonical allocated source
inside the window, and does not identify the window image with all of the
literal zero fibre. -/
theorem exists_owned_common_euclidean_topological_zeroSlice_window
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    ∃ r : ℝ, 0 < r ∧
      let C := closedBall p0 r
      IsCompact C ∧ MeasurableSet C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target ∧
      ∀ t,
        WithLp.toLp 2 (p0.fst, t) ∈ C →
        actualZeroSlice data hclean x t =
          (euclideanRankSelectedProductChart data.forward hf x).symm
            (WithLp.toLp 2 (p0.fst, t)) ∧
        (actualZeroSlice data hclean x t ∈ data.stratum alpha ↔
          p0.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x)) := by
  dsimp only
  obtain ⟨r, hr, hcompact, hmeasurable, htarget, hlocal⟩ :=
    exists_compact_borel_owned_euclideanLocalInverseCell data hclean howner alpha hx
  refine ⟨r, hr, hcompact, hmeasurable, htarget, ?_⟩
  intro t ht
  obtain ⟨heq, hstratum⟩ := hlocal (WithLp.toLp 2 (_ , t)) ht
  constructor
  · exact heq
  · simpa [actualZeroSlice] using hstratum

end

end VPSP.P2NSRSFixedSourceCommonWindow

#print axioms VPSP.P2NSRSFixedSourceCommonWindow.exists_owned_common_euclidean_topological_zeroSlice_window
