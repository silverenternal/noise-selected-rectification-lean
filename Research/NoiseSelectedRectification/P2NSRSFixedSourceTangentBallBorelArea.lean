import Research.NoiseSelectedRectification.P2NSRSFixedSourceDerivedImageContainment
import Research.NoiseSelectedRectification.P2NSRSFixedSourceWindowImageSubset
import Research.NoiseSelectedRectification.P2ActualBochnerSliceArea

/-!
# Fixed-source tangent-ball Borel pullback

For a single owned source, a Borel ambient set already lying in the image of
an explicitly derived closed tangent ball has an exact Borel pullback through
the actual slice on the same derived common coordinate window.  This is local
and fixed-source only; it neither uses allocation nor identifies a whole fibre.
-/

namespace VPSP.P2NSRSFixedSourceTangentBallBorelArea

open Metric Set Topology MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFixedSourceCommonWindow
open VPSP.P2NSRSFixedSourceWindowImageSubset
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualBochnerSliceArea
open VPSP.P2ActualInverseTangentJacobian VPSP.P1RectangularNormalGram

noncomputable section

/-- A Borel ambient set contained in the actual image of the derived closed
half-radius tangent ball has an exact Borel pullback on the *same* common
coordinate window.  The set is required to be Borel and to have the displayed
local image certificate; no global image assertion is made. -/
theorem exists_owned_common_window_tangentBall_borel_pullback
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
      ∀ B : Set (NSRSAmbient d), MeasurableSet B →
        B ⊆ actualZeroSlice data hclean x '' closedBall p0.snd (r / 2) →
        MeasurableSet
          ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' C ∩
            (actualZeroSlice data hclean x) ⁻¹' B) ∧
        actualZeroSlice data hclean x ''
          ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' C ∩
            (actualZeroSlice data hclean x) ⁻¹' B) = B := by
  dsimp only
  classical
  obtain ⟨r, hr, hcompact, hC, htarget, hlocal⟩ :=
    exists_owned_common_euclidean_topological_zeroSlice_window
      data hclean howner alpha hx
  refine ⟨r, hr, hcompact, hC, htarget, ?_⟩
  intro B hB hBball
  apply borel_subset_actualImage_pullback
    (C := closedBall _ r) (hC := hC)
    (coordinate := fun t => WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t))
    (hcoordinate := (WithLp.homeomorphProd 2
      (fderiv ℝ data.forward x).toLinearMap.range
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
    (localInverse := (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).symm)
    (fallback := fun _ => x)
    (hlocal := (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).continuousOn_symm.mono htarget)
    (hfallback := continuous_const.continuousOn)
    (actual := actualZeroSlice data hclean x)
    (hactual := fun t ht => (hlocal t ht).1)
    (B := B) (hB := hB)
  exact hBball.trans (by
    intro y hy
    rcases hy with ⟨t, ht, rfl⟩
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
    exact (mem_closedBall.mp ht).trans hle)


/-- The preceding local Borel pullback can be restricted further to a tangent
ball on which the existing actual-slice area formula applies.  Thus every
Borel ambient set with the displayed small-ball image certificate is recovered
by one Borel tangent cell, and that very cell satisfies the established local
Hausdorff integral identity.  This remains a fixed-source local theorem. -/
theorem exists_owned_common_window_tangentBall_borel_pullback_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      let C := closedBall p0 r
      IsCompact C ∧ MeasurableSet C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target ∧
      (∀ t ∈ closedBall p0.snd s,
        fderiv ℝ (actualZeroSlice data hclean x) t =
          actualTangentMap data hclean x (p0.fst, t)) ∧
      ContinuousOn (actualZeroSlice data hclean x) (closedBall p0.snd s) ∧
      ∀ B : Set (NSRSAmbient d), MeasurableSet B →
        B ⊆ actualZeroSlice data hclean x '' closedBall p0.snd (min (r / 2) s) →
        let cell := closedBall p0.snd (min (r / 2) s) ∩
          ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' C ∩
            (actualZeroSlice data hclean x) ⁻¹' B)
        MeasurableSet cell ∧
        actualZeroSlice data hclean x '' cell = B ∧
        (∀ t ∈ cell, actualZeroSlice data hclean x t ∈ data.stratum alpha) ∧
        Measure.euclideanHausdorffMeasure n (actualZeroSlice data hclean x '' cell) =
          ∫⁻ t in cell, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
            ∂(Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  classical
  obtain ⟨r, hr, hcompact, hC, htarget, hlocal⟩ :=
    exists_owned_common_euclidean_topological_zeroSlice_window data hclean howner alpha hx
  obtain ⟨sArea, hsArea, hderiv, harea⟩ :=
    exists_owned_actualZeroSlice_area_formula data hclean x howner alpha hx
  obtain ⟨sContinuous, hsContinuous, hcontinuous, _⟩ :=
    exists_actualSlice_continuous_density_closedBall data hclean x howner alpha hx
  let s := min sArea sContinuous
  have hs : 0 < s := lt_min hsArea hsContinuous
  have hs_area : closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd s ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd sArea :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hs_continuous : closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd s ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd sContinuous :=
    closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨r, s, hr, hs, hcompact, hC, htarget,
    (fun t ht => hderiv t (hs_area ht)),
    hcontinuous.mono hs_continuous, ?_⟩
  intro B hB hBball
  have hBhalf : B ⊆ actualZeroSlice data hclean x '' closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd (r / 2) :=
    hBball.trans (Set.image_mono (closedBall_subset_closedBall (min_le_left _ _)))
  have hhalf_to_C : actualZeroSlice data hclean x '' closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd (r / 2) ⊆
      actualZeroSlice data hclean x ''
        ((fun t => WithLp.toLp 2
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst, t)) ⁻¹'
          closedBall (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x) r) := by
    rintro y ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    change WithLp.toLp 2
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t) ∈
      closedBall (euclideanRankSelectedProductCoordinate data.forward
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
  obtain ⟨hpull_meas, _hpull_image⟩ :=
    borel_subset_actualImage_pullback
      (C := closedBall _ r) (hC := hC)
      (coordinate := fun t => WithLp.toLp 2
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t))
      (hcoordinate := (WithLp.homeomorphProd 2
        (fderiv ℝ data.forward x).toLinearMap.range
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker).symm.continuous.comp
          (continuous_const.prodMk continuous_id))
      (localInverse := (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm)
      (fallback := fun _ => x)
      (hlocal := (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).continuousOn_symm.mono htarget)
      (hfallback := continuous_const.continuousOn)
      (actual := actualZeroSlice data hclean x)
      (hactual := fun t ht => (hlocal t ht).1)
      (B := B) (hB := hB) (hBsub := hBhalf.trans hhalf_to_C)
  let q := min (r / 2) s
  let cell := closedBall
    (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x).snd q ∩
    ((fun t => WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t)) ⁻¹' closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x) r ∩
      (actualZeroSlice data hclean x) ⁻¹' B)
  have hcell_meas : MeasurableSet cell :=
    Metric.isClosed_closedBall.measurableSet.inter hpull_meas
  have hcell_sub : cell ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd s := by
    intro t ht
    exact (mem_closedBall.mp ht.1).trans (min_le_right _ _)
  have hcell_image : actualZeroSlice data hclean x '' cell = B := by
    apply Subset.antisymm
    · rintro y ⟨t, ht, rfl⟩
      exact ht.2.2
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := hBball hy
      refine ⟨t, ⟨ht, ?_, hy⟩, rfl⟩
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
      exact (mem_closedBall.mp ht).trans ((min_le_left _ _).trans hle)
  obtain ⟨howned, harea_cell⟩ := harea cell (hcell_sub.trans hs_area) hcell_meas
  exact ⟨hcell_meas, hcell_image, howned, harea_cell⟩

end
end VPSP.P2NSRSFixedSourceTangentBallBorelArea

#print axioms VPSP.P2NSRSFixedSourceTangentBallBorelArea.exists_owned_common_window_tangentBall_borel_pullback
#print axioms VPSP.P2NSRSFixedSourceTangentBallBorelArea.exists_owned_common_window_tangentBall_borel_pullback_area
