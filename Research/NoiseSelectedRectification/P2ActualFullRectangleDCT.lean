import Research.NoiseSelectedRectification.P2FullRectangleRescaledDCT
import Research.NoiseSelectedRectification.P2NSRSLocalEvidenceLower

namespace VPSP.P2ActualFullRectangleDCT

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseRegularity
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSInverseCellProjectedGaussian
open VPSP.P2NSRSLocalEvidenceLower VPSP.P2FullRectangleRescaledDCT

noncomputable section

abbrev RawCoordinate {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :=
  (fderiv ℝ data.forward x).toLinearMap.range ×
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker

def actualRawResidual {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (p : RawCoordinate data x) : NSRSAmbient m :=
  data.residual (euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 p))

def actualRawMultiplier {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data) (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) (p : RawCoordinate data x) : ℝ :=
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  |(fderiv ℝ (fun w => Xi (e w)) (e.symm (WithLp.toLp 2 p))).det| *
    (prior.normalizingConstant * data.gaussianWeight (Xi (WithLp.toLp 2 p)))

def actualRectangleLimit {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data) (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) (r : ℝ) : ℝ :=
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  ∫ p : RawCoordinate data x,
    (closedBall p0.snd r).indicator (fun t => actualRawMultiplier hclean prior x (p0.fst, t) *
      Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, t) (p.1, 0)‖ ^ 2 / 2)) p.2

/-- A genuine positive-radius owned inverse rectangle has the full normal
and compact tangent rescaled integral limit. The returned geometric
certificates apply to exactly the same rectangle used in the limit. -/
theorem exists_actualRectangle_fullNormal_tangent_limit
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let chart := euclideanRankSelectedProductChart data.forward hf x
    ∃ r : ℝ, 0 < r ∧
      (∀ p ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r,
        WithLp.toLp 2 p ∈ chart.target ∧
        Xi (WithLp.toLp 2 p) = chart.symm (WithLp.toLp 2 p) ∧
        ContDiffAt ℝ 1 Xi (WithLp.toLp 2 p)) ∧
      Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
        rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x) (actualRawMultiplier hclean prior x) epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (actualRectangleLimit hclean prior x r)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  obtain ⟨L, r0, hr0, _hcompact, _hmeas, _hlip, htarget, hcell⟩ :=
    exists_compact_borel_lipschitz_c1_owned_euclideanLocalInverseCell
      data hclean howner alpha hx eRaw.symm
  let r := r0 / 2
  let C := closedBall p0.fst r ×ˢ closedBall p0.snd r
  have hinside : ∀ p ∈ C, WithLp.toLp 2 p ∈ closedBall p0 r0 := by
    intro p hp
    exact mem_closedBall_of_coordinate_bounds p0 (WithLp.toLp 2 p) hr0.le hp.1 hp.2
  have hXiC1 : ∀ p ∈ C, ContDiffAt ℝ 1 Xi (WithLp.toLp 2 p) :=
    fun p hp => (hcell _ (hinside p hp)).2.1
  have hrawC1 : ∀ p ∈ C, ContDiffAt ℝ 1 (fun q => Xi (WithLp.toLp 2 q)) p := by
    intro p hp
    exact (hXiC1 p hp).comp p WithLp.contDiff_toLp.contDiffAt
  have hR : ∀ p ∈ C, DifferentiableAt ℝ (actualRawResidual data hclean x) p := by
    intro p hp
    have hres : ContDiff ℝ 1 data.residual := hf.sub contDiff_const
    exact (hres.contDiffAt.comp p (hrawC1 p hp)).differentiableAt_one
  have hzero : ∀ t ∈ closedBall p0.snd r,
      actualRawResidual data hclean x (p0.fst, t) = 0 := by
    intro t ht
    have hp : (p0.fst, t) ∈ C := ⟨mem_closedBall_self (half_pos hr0).le, ht⟩
    have hx' : Xi (WithLp.toLp 2 (p0.fst, t)) ∈ data.stratum alpha :=
      ((hcell _ (hinside _ hp)).2.2).mpr rfl
    exact sub_eq_zero.mpr (forward_eq_target_of_mem_stratum data alpha hx')
  have hfst : p0.fst = derivativeRangeProjection (fderiv ℝ data.forward x) data.target := by
    change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
    rw [forward_eq_target_of_mem_stratum data alpha hx]
  have hprojection : ∀ p ∈ C, ‖p.1 - p0.fst‖ ≤ ‖actualRawResidual data hclean x p‖ := by
    intro p hp
    simpa only [actualRawResidual, hfst, WithLp.toLp_fst] using
      norm_projectedCoordinate_le_residual data hclean x (WithLp.toLp 2 p)
        (htarget (hinside p hp)) (hcell _ (hinside p hp)).1
  have hH : ContinuousOn (actualRawMultiplier hclean prior x) C := by
    intro p hp
    have hphi : ContDiffAt ℝ 1 phi (e.symm (WithLp.toLp 2 p)) := by
      have hh : ContDiffAt ℝ 1 Xi (e (e.symm (WithLp.toLp 2 p))) := by simpa using hXiC1 p hp
      exact hh.comp _ e.contDiff.contDiffAt
    have hcoord : Continuous (fun q : RawCoordinate data x => e.symm (WithLp.toLp 2 q)) :=
      e.symm.continuous.comp (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous
    have houter : ContinuousAt (fun w : NSRSAmbient d => |(fderiv ℝ phi w).det|)
        (e.symm (WithLp.toLp 2 p)) :=
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        (hphi.continuousAt_fderiv (by norm_num))).abs
    have hdet := houter.comp (f := fun q : RawCoordinate data x => e.symm (WithLp.toLp 2 q))
      (x := p) (hcoord.continuousAt (x := p))
    have hweight := prior.continuous_gaussianDensity.continuousAt.comp
      (f := fun q : RawCoordinate data x => Xi (WithLp.toLp 2 q)) (x := p)
      (hrawC1 p hp).continuousAt
    exact (hdet.mul hweight).continuousWithinAt
  refine ⟨r, half_pos hr0, ?_, ?_⟩
  · intro p hp
    exact ⟨htarget (hinside p hp), (hcell _ (hinside p hp)).1, hXiC1 p hp⟩
  · exact tendsto_rescaledRectangleIntegral p0.fst (half_pos hr0)
      (closedBall p0.snd r) (isCompact_closedBall _ _) _ _ hR hzero hprojection hH

end
end VPSP.P2ActualFullRectangleDCT

#print axioms VPSP.P2ActualFullRectangleDCT.exists_actualRectangle_fullNormal_tangent_limit
