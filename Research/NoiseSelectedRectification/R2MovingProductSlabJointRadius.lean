import Research.NoiseSelectedRectification.R2MovingNormalSlabCOV

/-!
# One joint local radius for the R2 moving product slab

The product-slab evidence lower bound and the residual-sublevel inclusion
must use one literal inverse-coordinate neighbourhood.  This atom intersects
the previously independent COV/likelihood and residual-control radii.
-/

namespace VPSP.R2MovingProductSlabJointRadius

open Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSInverseResidualUpper
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.R2MovingNormalSlabCOV

noncomputable section

/-- One positive F-derived inverse-coordinate radius simultaneously supports
the COV cell, its live density/Jacobian floor, the normal Gaussian lower
profile, and an upper bound for the literal residual. -/
theorem exists_commonRadius_inverseCOV_densityFloor_likelihoodLower_residualUpper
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
    ∃ r : Real, 0 < r ∧ ∃ c : Real, 0 < c ∧ ∃ Llike Lres : NNReal,
      ∀ p ∈ closedBall p0 r,
        p ∈ chart.target ∧
        Xi p = chart.symm p ∧
        ContDiffAt Real 1 Xi p ∧
        c ≤ |(fderiv Real (fun w => Xi (e w)) (e.symm p)).det| *
          (prior.normalizingConstant * data.gaussianWeight (Xi p)) ∧
        (∀ epsilon : Real, 0 < epsilon →
          Real.exp (-((Llike : Real) * ‖p.fst -
            derivativeRangeProjection (fderiv Real data.forward x) data.target‖) ^ 2 /
              (2 * epsilon ^ 2)) ≤ residualGaussianLikelihood data epsilon (Xi p)) ∧
        ‖data.residual (Xi p)‖ ≤ (Lres : Real) *
          ‖p.fst - derivativeRangeProjection (fderiv Real data.forward x) data.target‖ := by
  dsimp only
  let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let chart := euclideanRankSelectedProductChart data.forward hf x
  obtain ⟨r0, hr0, c, hc, Llike, hcommon⟩ :=
    exists_commonRadius_inverseCOV_densityFloor_likelihoodLower
      hclean howner prior alpha hx
  obtain ⟨rres, hrres, Lres, hres⟩ :=
    exists_pos_radius_inverseResidual_le_normal data hclean howner alpha hx
  let r := min r0 rres
  refine ⟨r, lt_min hr0 hrres, c, hc, Llike, Lres, ?_⟩
  intro p hp
  have hp0 : p ∈ closedBall p0 r0 :=
    closedBall_subset_closedBall (min_le_left _ _) hp
  have hpr : p ∈ closedBall p0 rres :=
    closedBall_subset_closedBall (min_le_right _ _) hp
  exact ⟨(hcommon p hp0).1, (hcommon p hp0).2.1,
    (hcommon p hp0).2.2.1, (hcommon p hp0).2.2.2.1,
    (hcommon p hp0).2.2.2.2, hres p hpr⟩

end
end VPSP.R2MovingProductSlabJointRadius

#print axioms VPSP.R2MovingProductSlabJointRadius.exists_commonRadius_inverseCOV_densityFloor_likelihoodLower_residualUpper
