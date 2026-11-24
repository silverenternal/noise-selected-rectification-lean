import Research.NoiseSelectedRectification.R2MovingProductSlabJointRadius
import Research.NoiseSelectedRectification.R2MovingProductSlabGaussianCOV
import Research.NoiseSelectedRectification.R2MovingNormalSlabProductVolume
import Research.NoiseSelectedRectification.R2LocalSlabPriorMass

/-!
# One-witness R2 moving slab: evidence and residual sublevel mass

This atom keeps the quantifier discipline which the separate local results
leave implicit.  The same radius, obtained by intersecting the COV/likelihood
and residual-control neighbourhoods, is used for both the literal nonlinear
slab's Gaussian mass and its containment in the actual residual sublevel.
It is local to one clean stratum point.
-/

namespace VPSP.R2MovingProductSlabJointSublevel

open Set Metric MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.R2MovingProductSlabJointRadius VPSP.R2MovingNormalSlabProductVolume
open VPSP.R2MovingProductSlabGaussianCOV VPSP.R2LocalSlabPriorMass

noncomputable section

/-- One F-derived radius supplies both the actual Gaussian lower bound and
the residual-sublevel inclusion for precisely the same nonlinear product
slab. -/
theorem exists_joint_movingProductSlab_gaussian_and_sublevel
    {d m : Nat} {iota : Type*} [Countable iota]
    {data : NSRSFibreSkeleton d m iota} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : iota) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    ∃ s : Real, 0 < s ∧ ∃ c : Real, 0 < c ∧ ∃ Lres : NNReal,
      ∀ epsilon : Real, 0 < epsilon → epsilon ≤ s →
        let C0 := closedBall p0.fst epsilon ×ˢ closedBall p0.snd s
        let C := WithLp.toLp 2 '' C0
        c * epsilon ^ data.normalRank x ≤
          ∫ z in Xi '' C, residualGaussianLikelihood data epsilon z ∂mu ∧
        Xi '' C ⊆ {z | ‖data.residual z‖ ≤ (Lres : Real) * epsilon} := by
  dsimp only
  let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 Real
    (fderiv Real data.forward x).toLinearMap.range
    (fderiv Real (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  let chart := euclideanRankSelectedProductChart data.forward hf x
  obtain ⟨r, hr, cA, hcA, L, Lres, hcommon⟩ :=
    exists_commonRadius_inverseCOV_densityFloor_likelihoodLower_residualUpper
      hclean howner prior alpha hx
  let s := r / 2
  have hs : 0 < s := half_pos hr
  have hfst : p0.fst = derivativeRangeProjection (fderiv Real data.forward x) data.target := by
    change derivativeRangeProjection (fderiv Real data.forward x) (data.forward x) = _
    rw [forward_eq_target_of_mem_stratum data alpha hx]
  obtain ⟨cG, hcG, hG⟩ :=
    exists_movingNormalSlab_gaussianIntegral_ge_noise_pow eRaw p0.fst p0.snd hs L.coe_nonneg
  refine ⟨s, hs, cA * cG, mul_pos hcA hcG, Lres, ?_⟩
  intro epsilon hepsilon hsmall
  let C0 := closedBall p0.fst epsilon ×ˢ closedBall p0.snd s
  let C := WithLp.toLp 2 '' C0
  let S := e ⁻¹' C
  let R := eRaw ⁻¹' C0
  let G : NSRSAmbient d → Real := fun w =>
    Real.exp (-((L : Real) * ‖(eRaw w).fst - p0.fst‖) ^ 2 / (2 * epsilon ^ 2))
  let A : NSRSAmbient d → Real := fun w =>
    |(fderiv Real (fun v => Xi (e v)) w).det| *
      (prior.normalizingConstant * data.gaussianWeight (Xi (e w)))
  have heRawfst (w : NSRSAmbient d) : (eRaw w).fst = (e w).fst := by rfl
  have hC0 : IsCompact C0 :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hC : IsCompact C := by
    exact hC0.image (WithLp.contDiff_toLp (𝕜 := Real) (n := 1)).continuous
  have hinside : C ⊆ closedBall p0 r := by
    rintro q ⟨p, hp, rfl⟩
    exact VPSP.P2NSRSLocalEvidenceLower.mem_closedBall_of_coordinate_bounds p0
      (WithLp.toLp 2 p) hr.le (hp.1.trans hsmall) hp.2
  have htarget : C ⊆ chart.target := fun q hq => (hcommon q (hinside hq)).1
  have hagree : ∀ q ∈ C, Xi q = chart.symm q := fun q hq =>
    (hcommon q (hinside hq)).2.1
  have hc1 : ∀ q ∈ C, ContDiffAt Real 1 Xi q := fun q hq =>
    (hcommon q (hinside hq)).2.2.1
  have hSR : S = R := by
    simpa only [S, R, C, C0] using
      (movingProductSlab_preimage_eq_rawProductPreimage hclean x C0)
  have hScompact : IsCompact S := e.toHomeomorph.isCompact_preimage.mpr hC
  have hGint : IntegrableOn G S volume := by
    have hGc : Continuous G := by dsimp [G]; fun_prop
    exact hGc.continuousOn.integrableOn_compact hScompact
  have hsmallG : cG * epsilon ^ data.normalRank x ≤ ∫ w in S, G w := by
    rw [hSR]
    change cG * epsilon ^ Module.finrank Real
      (fderiv Real data.forward x).toLinearMap.range ≤ ∫ w in R, G w
    simpa only [R, C0, G, eRaw, hfst] using hG epsilon hepsilon hsmall
  have hInt := integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_of_isCompact
    hclean prior x C hC hc1 epsilon
  have hmono : cA * (∫ w in S, G w) ≤
      ∫ w in S, A w * residualGaussianLikelihood data epsilon (Xi (e w)) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hGint.const_mul cA)
      (show IntegrableOn (fun w => A w * residualGaussianLikelihood data epsilon (Xi (e w))) S volume by
        simpa [A, S, Xi, e, mul_assoc] using hInt)
    filter_upwards [ae_restrict_mem hScompact.measurableSet] with w hw
    have ha : cA ≤ A w := by
      have hh := (hcommon (e w) (hinside hw)).2.2.2.1
      rw [e.symm_apply_apply] at hh
      simpa only [A] using hh
    have hg : G w ≤ residualGaussianLikelihood data epsilon (Xi (e w)) := by
      have hh := (hcommon (e w) (hinside hw)).2.2.2.2.1 epsilon hepsilon
      change Real.exp (-((L : Real) * ‖(eRaw w).fst - p0.fst‖) ^ 2 /
        (2 * epsilon ^ 2)) ≤ _
      rw [heRawfst]
      simpa only [hfst] using hh
    exact (mul_le_mul_of_nonneg_right ha (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hg (hcA.le.trans ha))
  constructor
  · rw [integralOn_euclideanLocalInverse_image_residualGaussianLikelihood_eq_gaussianCOV
      hclean prior x C hC.measurableSet htarget hagree hc1 epsilon]
    have hfinal := (mul_le_mul_of_nonneg_left hsmallG hcA.le).trans hmono
    simpa [A, G, S, Xi, e, mul_assoc] using hfinal
  · rintro z ⟨q, hq, rfl⟩
    have hres := (hcommon q (hinside hq)).2.2.2.2.2
    rw [← hfst] at hres
    exact hres.trans (mul_le_mul_of_nonneg_left (by
      rcases hq with ⟨p, hp, rfl⟩
      exact hp.1) Lres.coe_nonneg)

/-- The same-witness theorem gives a genuine prior-mass and residual-sublevel
power lower bound.  No global sublevel coverage is used. -/
theorem exists_joint_sublevelMass_ge_noise_pow
    {d m : Nat} {iota : Type*} [Countable iota]
    {data : NSRSFibreSkeleton d m iota} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : iota) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ s : Real, 0 < s ∧ ∃ c : Real, 0 < c ∧ ∃ Lres : NNReal,
      ∀ epsilon : Real, 0 < epsilon → epsilon ≤ s →
        c * epsilon ^ data.normalRank x ≤
          sublevelMass mu (fun z => ‖data.residual z‖) ((Lres : Real) * epsilon) := by
  obtain ⟨s, hs, c, hc, Lres, hjoint⟩ :=
    exists_joint_movingProductSlab_gaussian_and_sublevel hclean howner prior alpha hx
  refine ⟨s, hs, c, hc, Lres, ?_⟩
  intro epsilon hepsilon hsmall
  let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let C0 := closedBall p0.fst epsilon ×ˢ closedBall p0.snd s
  let C := WithLp.toLp 2 '' C0
  have hfin : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
      (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hepsilon
  have hmass : c * epsilon ^ data.normalRank x ≤ mu.real (Xi '' C) :=
    local_mass_lower_of_likelihood_lower mu (residualGaussianLikelihood data epsilon)
      (fun e => Xi '' (WithLp.toLp 2 ''
        (closedBall p0.fst e ×ˢ closedBall p0.snd s)))
      hepsilon hfin
      (fun z => (residualGaussianLikelihood_nonneg_le_one data hepsilon z).2)
      (hjoint epsilon hepsilon hsmall).1
  exact VPSP.R2LocalRectangleSublevel.lower_sublevelMass_of_subset mu
    (fun z => ‖data.residual z‖) (Xi '' C)
    (hjoint epsilon hepsilon hsmall).2 hmass

end
end VPSP.R2MovingProductSlabJointSublevel

#print axioms VPSP.R2MovingProductSlabJointSublevel.exists_joint_movingProductSlab_gaussian_and_sublevel
#print axioms VPSP.R2MovingProductSlabJointSublevel.exists_joint_sublevelMass_ge_noise_pow
