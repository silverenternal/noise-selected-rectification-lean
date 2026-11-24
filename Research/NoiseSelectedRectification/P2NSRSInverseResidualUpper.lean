import Research.NoiseSelectedRectification.P2NSRSInverseCellProjectedGaussian

namespace VPSP.P2NSRSInverseResidualUpper

open Set Filter Topology MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseRegularity
open VPSP.P2NSRSCanonicalComplementSuppression

noncomputable section

variable {A T : Type*} [NormedAddCommGroup A] [NormedAddCommGroup T]

/-- Replacing only the normal coordinate by its base value stays at least
as close to the base point. -/
theorem dist_normalRetraction_le (p0 p : WithLp 2 (A × T)) :
    dist (WithLp.toLp 2 (p0.fst, p.snd)) p0 ≤ dist p p0 := by
  have heq : WithLp.toLp 2 (p0.fst, p.snd) - p0 =
      WithLp.toLp 2 (0, p.snd - p0.snd) := by
    apply WithLp.ofLp_injective
    ext <;> simp
  rw [dist_eq_norm, heq, WithLp.norm_toLp_snd]
  simpa only [dist_eq_norm] using WithLp.dist_snd_le p p0

theorem dist_normalRetraction (p0 p : WithLp 2 (A × T)) :
    dist p (WithLp.toLp 2 (p0.fst, p.snd)) = ‖p.fst - p0.fst‖ := by
  have heq : p - WithLp.toLp 2 (p0.fst, p.snd) =
      WithLp.toLp 2 (p.fst - p0.fst, 0) := by
    apply WithLp.ofLp_injective
    ext <;> simp
  rw [dist_eq_norm, heq, WithLp.norm_toLp_fst]

/-- Actual inverse residual is locally controlled above by the normal
coordinate displacement. Radius and constant are extracted from clean
geometry and ownership, not from a supplied residual comparison. -/
theorem exists_pos_radius_inverseResidual_le_normal
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : NNReal,
      ∀ p ∈ Metric.closedBall (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x) r,
        ‖data.residual (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x p)‖ ≤
            L * ‖p.fst - derivativeRangeProjection (fderiv ℝ data.forward x) data.target‖ := by
  let hf := hclean.1.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  obtain ⟨r0, hr0, _htarget, hcell⟩ :=
    exists_owned_euclideanLocalInverseC1Ball data hclean howner alpha hx eRaw.symm
  have hp0 : p0 ∈ Metric.ball p0 r0 := Metric.mem_ball_self hr0
  have hcomp : ContDiffAt ℝ 1 (fun p => data.forward (Xi p)) p0 :=
    hf.contDiffAt.comp p0 (hcell p0 hp0).2.1
  obtain ⟨L, U, hU, hLip⟩ := hcomp.exists_lipschitzOnWith
  obtain ⟨rho, hrho, hball⟩ := Metric.mem_nhds_iff.mp hU
  let r := min r0 rho / 2
  have hr : 0 < r := half_pos (lt_min hr0 hrho)
  have hrr0 : r < r0 := (half_lt_self (lt_min hr0 hrho)).trans_le (min_le_left _ _)
  have hrrho : r < rho := (half_lt_self (lt_min hr0 hrho)).trans_le (min_le_right _ _)
  have hsub0 : Metric.closedBall p0 r ⊆ Metric.ball p0 r0 :=
    Metric.closedBall_subset_ball hrr0
  have hsubU : Metric.closedBall p0 r ⊆ U :=
    (Metric.closedBall_subset_ball hrrho).trans hball
  have hfst : p0.fst = derivativeRangeProjection (fderiv ℝ data.forward x) data.target := by
    change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
    rw [forward_eq_target_of_mem_stratum data alpha hx]
  refine ⟨r, hr, L, ?_⟩
  intro p hp
  let b := WithLp.toLp 2 (p0.fst, p.snd)
  have hb : b ∈ Metric.closedBall p0 r :=
    (dist_normalRetraction_le p0 p).trans (Metric.mem_closedBall.mp hp)
  have hbstratum : Xi b ∈ data.stratum alpha :=
    ((hcell b (hsub0 hb)).2.2).mpr rfl
  have hbzero : data.forward (Xi b) = data.target :=
    forward_eq_target_of_mem_stratum data alpha hbstratum
  have h := hLip.dist_le_mul p (hsubU hp) b (hsubU hb)
  rw [hbzero, dist_eq_norm, dist_normalRetraction p0 p, hfst] at h
  exact h

/-- A genuine lower Gaussian likelihood bound on an F-derived inverse cell.
The constant controls residual growth, and is independent of positive noise. -/
theorem exists_pos_radius_gaussianLikelihood_lower
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : NNReal,
      ∀ p ∈ Metric.closedBall (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x) r,
        ∀ epsilon : ℝ, 0 < epsilon →
          Real.exp (-((L : ℝ) * ‖p.fst - derivativeRangeProjection
            (fderiv ℝ data.forward x) data.target‖) ^ 2 / (2 * epsilon ^ 2)) ≤
          residualGaussianLikelihood data epsilon
            (euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) x p) := by
  obtain ⟨r, hr, L, hbound⟩ :=
    exists_pos_radius_inverseResidual_le_normal data hclean howner alpha hx
  refine ⟨r, hr, L, ?_⟩
  intro p hp epsilon hepsilon
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply neg_le_neg
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg _))).mpr
    (hbound p hp)

end
end VPSP.P2NSRSInverseResidualUpper

#print axioms VPSP.P2NSRSInverseResidualUpper.exists_pos_radius_inverseResidual_le_normal

#print axioms VPSP.P2NSRSInverseResidualUpper.exists_pos_radius_gaussianLikelihood_lower
