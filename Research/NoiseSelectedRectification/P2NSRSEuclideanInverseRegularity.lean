import Research.NoiseSelectedRectification.P2NSRSEuclideanProductOwnership
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Euclidean regularity of the owned inverse cell

The original rank-selected IFT chart is topological in the ordinary product
norm, while the normal Gaussian calculation is carried out in the explicit
`WithLp 2` product.  This file derives, rather than assumes, the missing
local bridge: on one literal-owned Euclidean ball, the strict Euclidean local
inverse agrees with the IFT inverse and is `C¹` there.  The proof keeps the
two normed structures distinct and transports regularity through the actual
linear `WithLp.ofLp` map.

This is still not a coarea theorem.  It supplies the common local domain on
which a later area/coarea instantiation may legitimately use both the
Euclidean normal metric and the physical inverse chart.
-/

namespace VPSP.P2NSRSEuclideanInverseRegularity

open Filter Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSInverseProductOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanProductOwnership
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- `C¹` regularity of the raw IFT inverse transports to the Euclidean target
through the literal `WithLp.ofLp` continuous linear equivalence.  This lemma
is intentionally pointwise: agreement with the strict Euclidean local
inverse is handled separately on an owned ball. -/
theorem contDiffAt_euclideanRankSelectedProductChart_symm_of_raw
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hraw : ContDiffAt ℝ 1
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm (WithLp.ofLp q)) :
    ContDiffAt ℝ 1
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm q := by
  change ContDiffAt ℝ 1
    (fun w => (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).symm (WithLp.ofLp w)) q
  exact hraw.comp q WithLp.contDiff_ofLp.contDiffAt

/-- A literal stratum point has one Euclidean ball on which the strict
Euclidean local inverse is the actual chart inverse, is `C¹` at every point,
and recognizes the stratum by the frozen normal coordinate.  The `C¹` claim
comes from the nonzero determinant of the *actual* ambientized raw chart at
each corresponding source point; it is not extrapolated from a base-germ. -/
theorem exists_owned_euclideanLocalInverseC1Ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let U := Metric.ball q0 r
      U ⊆ (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target ∧
      ∀ q ∈ U,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q =
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).symm q ∧
        ContDiffAt ℝ 1
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x) q ∧
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let rawChart := rankSelectedOrthogonalProductChart data.forward hf x
  let euclideanChart := euclideanRankSelectedProductChart data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  rcases exists_owned_c1_inverseProductBall data hclean howner alpha hx target_to_ambient with
    ⟨rraw, hrraw, htargetRaw, hstratumRaw, hc1raw⟩
  have hagree : {q |
      euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
        euclideanChart.symm q} ∈ 𝓝 q0 := by
    exact eventuallyEq_euclideanLocalInverse_euclideanChart_symm data.forward hf x
  rcases Metric.mem_nhds_iff.mp hagree with ⟨ragree, hragree, hagreeBall⟩
  let r := min rraw ragree
  have hr : 0 < r := lt_min hrraw hragree
  have hr_raw : r ≤ rraw := min_le_left _ _
  have hr_agree : r ≤ ragree := min_le_right _ _
  have hq0 : q0 = WithLp.toLp 2 (rawChart x) := by
    change WithLp.toLp 2 (rankSelectedProductCoordinate data.forward hf x x) = _
    rw [rankSelectedProductCoordinate_eq_chart]
  refine ⟨r, hr, ?_, ?_⟩
  · intro q hq
    let rawRegion :=
      Metric.ball (rawChart x).1 rraw ×ˢ Metric.ball (rawChart x).2 rraw
    have hqdist : dist q q0 < r := Metric.mem_ball.mp hq
    have hfst : dist q.fst q0.fst < rraw :=
      (WithLp.dist_fst_le q q0).trans_lt
        (lt_of_lt_of_le hqdist hr_raw)
    have hsnd : dist q.snd q0.snd < rraw :=
      (WithLp.dist_snd_le q q0).trans_lt
        (lt_of_lt_of_le hqdist hr_raw)
    have hraw : WithLp.ofLp q ∈ rawRegion := by
      change dist q.fst (rawChart x).1 < rraw ∧ dist q.snd (rawChart x).2 < rraw
      rw [hq0] at hfst hsnd
      exact ⟨hfst, hsnd⟩
    rw [mem_euclideanRankSelectedProductChart_target_iff]
    simpa [rawChart] using htargetRaw hraw
  · intro q hq
    let rawRegion :=
      Metric.ball (rawChart x).1 rraw ×ˢ Metric.ball (rawChart x).2 rraw
    have hqdist : dist q q0 < r := Metric.mem_ball.mp hq
    have hfst : dist q.fst q0.fst < rraw :=
      (WithLp.dist_fst_le q q0).trans_lt
        (lt_of_lt_of_le hqdist hr_raw)
    have hsnd : dist q.snd q0.snd < rraw :=
      (WithLp.dist_snd_le q q0).trans_lt
        (lt_of_lt_of_le hqdist hr_raw)
    have hraw : WithLp.ofLp q ∈ rawRegion := by
      change dist q.fst (rawChart x).1 < rraw ∧ dist q.snd (rawChart x).2 < rraw
      rw [hq0] at hfst hsnd
      exact ⟨hfst, hsnd⟩
    have hqagree :
        euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
          euclideanChart.symm q :=
      hagreeBall (Metric.mem_ball.mpr
        (lt_of_lt_of_le hqdist hr_agree))
    have hchartC1 : ContDiffAt ℝ 1 euclideanChart.symm q := by
      exact contDiffAt_euclideanRankSelectedProductChart_symm_of_raw
        data hclean x q (hc1raw (WithLp.ofLp q) hraw).2
    have hlocalAgree :
        euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x =ᶠ[𝓝 q]
          euclideanChart.symm := by
      apply Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr
          (lt_of_lt_of_le hqdist hr_agree)))
      exact hagreeBall
    refine ⟨hqagree, hchartC1.congr_of_eventuallyEq hlocalAgree, ?_⟩
    change ∀ q ∈ rawRegion,
      rawChart.symm q ∈ data.stratum alpha ↔
        q.1 = derivativeRangeProjection (fderiv ℝ data.forward x)
          (data.forward x) at hstratumRaw
    rw [hqagree, euclideanRankSelectedProductChart_symm_apply]
    simpa using hstratumRaw (WithLp.ofLp q) hraw

/-- The Euclidean inverse-germ may be selected on one compact Borel physical
cell that simultaneously carries its inherited Lipschitz bound, pointwise
`C¹` regularity, literal stratum ownership, and agreement with the original
IFT inverse.  This is the exact common domain needed by a future nonlinear
area/coarea step; it does **not** assert such a formula itself. -/
theorem exists_compact_borel_lipschitz_c1_owned_euclideanLocalInverseCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)] :
    ∃ K : NNReal, ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let C := Metric.closedBall q0 r
      IsCompact C ∧ MeasurableSet C ∧
      LipschitzOnWith K
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target ∧
      ∀ q ∈ C,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q =
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).symm q ∧
        ContDiffAt ℝ 1
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x) q ∧
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  rcases exists_owned_euclideanLocalInverseC1Ball
      data hclean howner alpha hx target_to_ambient with
    ⟨r1, hr1, htarget1, hcell1⟩
  rcases exists_compact_borel_lipschitz_owned_euclideanLocalInverseCell
      data hclean howner alpha hx with
    ⟨K, r2, hr2, _hcompact2, _hmeas2, hlip2, htarget2, hcell2⟩
  let r := min (r1 / 2) r2
  have hr : 0 < r := lt_min (by linarith) hr2
  have hr_lt_r1 : r < r1 := (min_le_left _ _).trans_lt (by linarith)
  have hr_le_r2 : r ≤ r2 := min_le_right _ _
  have hsub_c1 : Metric.closedBall q0 r ⊆ Metric.ball q0 r1 := by
    intro q hq
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq).trans_lt hr_lt_r1)
  have hsub_lip : Metric.closedBall q0 r ⊆ Metric.closedBall q0 r2 := by
    exact Metric.closedBall_subset_closedBall hr_le_r2
  refine ⟨K, r, hr, isCompact_closedBall _ _,
    Metric.isClosed_closedBall.measurableSet, hlip2.mono hsub_lip, ?_, ?_⟩
  · intro q hq
    exact htarget2 (hsub_lip hq)
  · intro q hq
    exact hcell1 q (hsub_c1 hq)

/-- Every compact owned Euclidean inverse cell has a derived positive noise
threshold under which any bounded coordinate displacement stays in that same
cell.  This is the chart-validity prerequisite for the genuine
`Xi (q₀ + ε v)` normal rescaling: it is derived from the existing cell radius
and does not introduce a separate tube radius or a caller-supplied chart
domain.  The direction `v` is deliberately allowed to be any Euclidean
product direction; the later normal-rescaling theorem will specialize it to
the residual block. -/
theorem exists_uniform_scaled_compact_owned_euclideanLocalInverseCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : NNReal, ∃ r epsilon₀ : ℝ, 0 < r ∧ 0 < epsilon₀ ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let C := Metric.closedBall q0 r
      IsCompact C ∧ MeasurableSet C ∧
      LipschitzOnWith K
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target ∧
      (∀ q ∈ C,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q =
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).symm q ∧
        ContDiffAt ℝ 1
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x) q ∧
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x))) ∧
      ∀ epsilon : ℝ, 0 ≤ epsilon → epsilon ≤ epsilon₀ →
        ∀ v, ‖v‖ ≤ M → q0 + epsilon • v ∈ C := by
  let q0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  rcases exists_compact_borel_lipschitz_c1_owned_euclideanLocalInverseCell
      data hclean howner alpha hx target_to_ambient with
    ⟨K, r, hr, hcompact, hmeas, hlip, htarget, hcell⟩
  let epsilon₀ := r / (M + 1)
  have hdenom : 0 < M + 1 := by linarith
  have hepsilon₀ : 0 < epsilon₀ := div_pos hr hdenom
  refine ⟨K, r, epsilon₀, hr, hepsilon₀, hcompact, hmeas, hlip, htarget, hcell, ?_⟩
  intro epsilon hepsilon_nonneg hepsilon_le v hv
  apply Metric.mem_closedBall.mpr
  calc
    dist (q0 + epsilon • v) q0 = ‖epsilon • v‖ := by simp [dist_eq_norm]
    _ = epsilon * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hepsilon_nonneg]
    _ ≤ epsilon * M := mul_le_mul_of_nonneg_left hv hepsilon_nonneg
    _ ≤ epsilon₀ * M := mul_le_mul_of_nonneg_right hepsilon_le hM
    _ ≤ epsilon₀ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hepsilon₀.le
    _ = r := by
      dsimp [epsilon₀]
      field_simp [ne_of_gt hdenom]

end

end VPSP.P2NSRSEuclideanInverseRegularity

#print axioms VPSP.P2NSRSEuclideanInverseRegularity.contDiffAt_euclideanRankSelectedProductChart_symm_of_raw
#print axioms VPSP.P2NSRSEuclideanInverseRegularity.exists_owned_euclideanLocalInverseC1Ball
#print axioms VPSP.P2NSRSEuclideanInverseRegularity.exists_compact_borel_lipschitz_c1_owned_euclideanLocalInverseCell
#print axioms VPSP.P2NSRSEuclideanInverseRegularity.exists_uniform_scaled_compact_owned_euclideanLocalInverseCell
