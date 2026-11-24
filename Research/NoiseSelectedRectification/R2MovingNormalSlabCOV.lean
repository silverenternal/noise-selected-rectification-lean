import Research.NoiseSelectedRectification.P2NSRSLocalEvidenceLower

/-!
# Common local COV data for a moving normal slab

The R2 moving-slab argument needs one and the same F-derived inverse cell for
the COV hypotheses, the live density/Jacobian floor, and the normal-coordinate
likelihood lower bound.  Earlier files established these facts with separate
existential radii.  This atom intersects those radii without identifying a
fixed cell with the moving normal slab.
-/

namespace VPSP.R2MovingNormalSlabCOV

open Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseCOV
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSInverseDensityFloor
open VPSP.P2NSRSInverseResidualUpper
open VPSP.P2NSRSCanonicalComplementSuppression

noncomputable section

/-- One positive F-derived radius simultaneously supports the literal inverse
chart, its COV regularity, a strictly positive live density/Jacobian floor,
and the Gaussian lower profile in the normal coordinate.  This is local data:
it provides neither a product-volume calculation for the moving slab nor a
global allocation. -/
theorem exists_commonRadius_inverseCOV_densityFloor_likelihoodLower
    {d m : Nat} {iota : Type*} [Countable iota]
    {data : NSRSFibreSkeleton d m iota} {mu : MeasureTheory.Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : iota) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    let chart := euclideanRankSelectedProductChart data.forward hf x
    ∃ r : Real, 0 < r ∧ ∃ c : Real, 0 < c ∧ ∃ L : NNReal,
      ∀ p ∈ closedBall p0 r,
        p ∈ chart.target ∧
        Xi p = chart.symm p ∧
        ContDiffAt Real 1 Xi p ∧
        c ≤ |(fderiv Real (fun w => Xi (e w)) (e.symm p)).det| *
          (prior.normalizingConstant * data.gaussianWeight (Xi p)) ∧
        ∀ epsilon : Real, 0 < epsilon →
          Real.exp (-((L : Real) * ‖p.fst -
            derivativeRangeProjection (fderiv Real data.forward x) data.target‖) ^ 2 /
              (2 * epsilon ^ 2)) ≤
            residualGaussianLikelihood data epsilon (Xi p) := by
  dsimp only
  let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 Real
    (fderiv Real data.forward x).toLinearMap.range
    (fderiv Real (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  let chart := euclideanRankSelectedProductChart data.forward hf x
  obtain ⟨_, r0, hr0, _, _, _, htarget, hcell, _⟩ :=
    exists_compact_owned_euclideanLocalInverseCOVCell data hclean howner alpha hx eRaw.symm
  obtain ⟨rA, hrA, c, hc, hA⟩ :=
    exists_pos_radius_liveDensity_lower hclean howner prior alpha hx
  obtain ⟨rL, hrL, L, hL⟩ :=
    exists_pos_radius_gaussianLikelihood_lower data hclean howner alpha hx
  let r := min r0 (min rA rL)
  refine ⟨r, lt_min hr0 (lt_min hrA hrL), c, hc, L, ?_⟩
  intro p hp
  have hp0 : p ∈ closedBall p0 r0 :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hp
  have hpA : p ∈ closedBall p0 rA :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hp
  have hpL : p ∈ closedBall p0 rL :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)) hp
  refine ⟨htarget hp0, (hcell p hp0).1, (hcell p hp0).2.1, hA p hpA, ?_⟩
  exact hL p hpL

end
end VPSP.R2MovingNormalSlabCOV

#print axioms VPSP.R2MovingNormalSlabCOV.exists_commonRadius_inverseCOV_densityFloor_likelihoodLower
