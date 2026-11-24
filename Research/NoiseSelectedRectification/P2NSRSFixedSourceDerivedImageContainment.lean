import Research.NoiseSelectedRectification.P2NSRSFixedSourceCommonWindow

/-!
# Fixed-source derived actual-slice image containment

The fixed owned common-window construction itself supplies a concrete tangent
source point in its actual zero-slice image.  This is deliberately only a
base-point source-side containment; it neither transports an allocated set
nor identifies the image with a zero fibre.
-/

namespace VPSP.P2NSRSFixedSourceDerivedImageContainment

open Metric Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFixedSourceCommonWindow
open VPSP.P2ActualTangentSliceArea

noncomputable section

/-- A derived common window contains the frozen-coordinate source point
`p0.snd`; consequently its actual zero-slice image contains the corresponding
actual slice point.  The containment is derived solely from the window's
closed-ball definition, and introduces no image-subset assumption. -/
theorem exists_owned_common_window_contains_frozen_source_image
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
      {actualZeroSlice data hclean x p0.snd} ⊆
        actualZeroSlice data hclean x ''
          ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' C) := by
  dsimp only
  obtain ⟨r, hr, hcompact, hmeasurable, htarget, hlocal⟩ :=
    exists_owned_common_euclidean_topological_zeroSlice_window
      data hclean howner alpha hx
  refine ⟨r, hr, hcompact, hmeasurable, htarget, ?_⟩
  intro y hy
  have hy_eq : y = actualZeroSlice data hclean x
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd := by
    simpa only [mem_singleton_iff] using hy
  rw [hy_eq]
  refine ⟨(euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x).snd, ?_, rfl⟩
  change WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst,
       (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd) ∈
    closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x) r
  have hprod : WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst,
       (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd) =
      euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x := by
    simp only [euclideanRankSelectedProductCoordinate]
    exact (WithLp.ofLp_toLp 2 _).symm
  rw [hprod]
  exact mem_closedBall_self hr.le


/-- The derived common coordinate window contains an explicit closed tangent
ball.  Hence the actual slice image of that source ball is contained in the
actual slice image of the common window.  This is a source-side containment
obtained from the metric product coordinates; no allocated ambient set or
whole-fibre image equality is assumed. -/
theorem exists_owned_common_window_contains_closed_tangent_ball_image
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
      actualZeroSlice data hclean x '' closedBall p0.snd (r / 2) ⊆
        actualZeroSlice data hclean x ''
          ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' C) := by
  dsimp only
  obtain ⟨r, hr, hcompact, hmeasurable, htarget, hlocal⟩ :=
    exists_owned_common_euclidean_topological_zeroSlice_window
      data hclean howner alpha hx
  refine ⟨r, hr, hcompact, hmeasurable, htarget, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  refine ⟨t, ?_, rfl⟩
  change WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t) ∈
    closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x) r
  have hp0 : WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst,
       (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd) =
      euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x := by
    apply WithLp.ofLp_injective
    change
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst,
       (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd) =
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).ofLp
    exact Prod.eta _
  have heq : WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t) -
      euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x =
      WithLp.toLp 2 (0, t -
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd) := by
    rw [← hp0, ← WithLp.toLp_sub]
    congr 1
    ext <;> simp
  rw [mem_closedBall, dist_eq_norm, heq, WithLp.norm_toLp_snd]
  have hle : r / 2 ≤ r := (half_lt_self hr).le
  exact (mem_closedBall.mp ht).trans hle

end
end VPSP.P2NSRSFixedSourceDerivedImageContainment

#print axioms VPSP.P2NSRSFixedSourceDerivedImageContainment.exists_owned_common_window_contains_frozen_source_image
#print axioms VPSP.P2NSRSFixedSourceDerivedImageContainment.exists_owned_common_window_contains_closed_tangent_ball_image
