import Research.NoiseSelectedRectification.P2ActualFullRectangleDCT

namespace VPSP.P2ActualWeightedRectangleDCT

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseRegularity
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSInverseCellProjectedGaussian
open VPSP.P2NSRSLocalEvidenceLower VPSP.P2FullRectangleRescaledDCT

open VPSP.P2ActualFullRectangleDCT

noncomputable section

def actualWeightedRectangleLimit {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data) (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) (r : ℝ) (psi : NSRSAmbient d → ℝ) : ℝ :=
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  ∫ p : RawCoordinate data x,
    (closedBall p0.snd r).indicator (fun t => (actualRawMultiplier hclean prior x (p0.fst, t) *
      psi (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 (p0.fst, t)))) *
      Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, t) (p.1, 0)‖ ^ 2 / 2)) p.2

/-- One F-derived rectangle below any positive cap supports every continuous
moving test weight, with its radius chosen before the test. -/
theorem exists_actualRectangle_fullNormal_tangent_weighted_integrable_limit_le
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {cap : ℝ} (hcap : 0 < cap) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let chart := euclideanRankSelectedProductChart data.forward hf x
    ∃ r : ℝ, 0 < r ∧ r ≤ cap ∧
      (∀ p ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r,
        WithLp.toLp 2 p ∈ chart.target ∧
        Xi (WithLp.toLp 2 p) = chart.symm (WithLp.toLp 2 p) ∧
        ContDiffAt ℝ 1 Xi (WithLp.toLp 2 p)) ∧
      ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      Integrable (fun p : RawCoordinate data x =>
        (closedBall p0.snd r).indicator (fun t =>
          (actualRawMultiplier hclean prior x (p0.fst, t) *
            psi (Xi (WithLp.toLp 2 (p0.fst, t)))) *
          Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x)
            (p0.fst, t) (p.1, 0)‖ ^ 2 / 2)) p.2) volume ∧
      Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
        rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x)
          (fun p => actualRawMultiplier hclean prior x p * psi (Xi (WithLp.toLp 2 p))) epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (actualWeightedRectangleLimit hclean prior x r psi)) := by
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
  let r := min (r0 / 2) cap
  have hr : 0 < r := lt_min (half_pos hr0) hcap
  have hrsmall : r ≤ r0 / 2 := min_le_left _ _
  let C := closedBall p0.fst r ×ˢ closedBall p0.snd r
  have hinside : ∀ p ∈ C, WithLp.toLp 2 p ∈ closedBall p0 r0 := by
    intro p hp
    exact mem_closedBall_of_coordinate_bounds p0 (WithLp.toLp 2 p) hr0.le
      (hp.1.trans hrsmall) (hp.2.trans hrsmall)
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
    have hp : (p0.fst, t) ∈ C := ⟨mem_closedBall_self hr.le, ht⟩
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
  refine ⟨r, hr, min_le_right _ _, ?_, ?_⟩
  · intro p hp
    exact ⟨htarget (hinside p hp), (hcell _ (hinside p hp)).1, hXiC1 p hp⟩
  · intro psi hpsi
    have htest : ContinuousOn (fun p : RawCoordinate data x => psi (Xi (WithLp.toLp 2 p))) C := by
      intro p hp
      exact (hpsi.continuousAt.comp (hrawC1 p hp).continuousAt).continuousWithinAt
    exact integrable_limit_and_tendsto_rescaledRectangleIntegral p0.fst hr
      (closedBall p0.snd r) (isCompact_closedBall _ _) _ _ hR hzero hprojection (hH.mul htest)

/-- One F-derived rectangle below any positive cap supports every continuous
moving test weight, with its radius chosen before the test. -/
theorem exists_actualRectangle_fullNormal_tangent_weighted_limit_le
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {cap : ℝ} (hcap : 0 < cap) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let chart := euclideanRankSelectedProductChart data.forward hf x
    ∃ r : ℝ, 0 < r ∧ r ≤ cap ∧
      (∀ p ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r,
        WithLp.toLp 2 p ∈ chart.target ∧
        Xi (WithLp.toLp 2 p) = chart.symm (WithLp.toLp 2 p) ∧
        ContDiffAt ℝ 1 Xi (WithLp.toLp 2 p)) ∧
      ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
        rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x)
          (fun p => actualRawMultiplier hclean prior x p * psi (Xi (WithLp.toLp 2 p))) epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (actualWeightedRectangleLimit hclean prior x r psi)) := by
  obtain ⟨r, hr, hrcap, hgeom, hall⟩ :=
    exists_actualRectangle_fullNormal_tangent_weighted_integrable_limit_le
      hclean howner prior alpha hx hcap
  exact ⟨r, hr, hrcap, hgeom, fun psi hpsi => (hall psi hpsi).2⟩


/-- One F-derived rectangle supports every continuous moving test weight. -/
theorem exists_actualRectangle_fullNormal_tangent_weighted_limit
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
      ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
        rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x)
          (fun p => actualRawMultiplier hclean prior x p * psi (Xi (WithLp.toLp 2 p))) epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (actualWeightedRectangleLimit hclean prior x r psi)) := by
  obtain ⟨r, hr, _hcap, hgeom, hlimit⟩ :=
    exists_actualRectangle_fullNormal_tangent_weighted_limit_le
      hclean howner prior alpha hx zero_lt_one
  exact ⟨r, hr, hgeom, hlimit⟩


end
end VPSP.P2ActualWeightedRectangleDCT

#print axioms VPSP.P2ActualWeightedRectangleDCT.exists_actualRectangle_fullNormal_tangent_weighted_limit

#print axioms VPSP.P2ActualWeightedRectangleDCT.exists_actualRectangle_fullNormal_tangent_weighted_limit_le

#print axioms VPSP.P2ActualWeightedRectangleDCT.exists_actualRectangle_fullNormal_tangent_weighted_integrable_limit_le
