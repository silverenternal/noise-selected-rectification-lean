import Research.NoiseSelectedRectification.G2_2AffineSheetGaussianPrior20260923
import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924
import Research.NoiseSelectedRectification.GaussianRadialTwistProbability

/-!
# Exact product law of the actual affine residual posterior

This file concerns the genuine `residualPosteriorMeasure`, formed from the
standard Gaussian prior and its full ambient evidence.  In the global
physical coordinate `(normal,tangent) = (v,s)`, its likelihood depends only
on the literal residual `v = (planeToPair z).2`.  Consequently the complete
posterior factors exactly into a noise-dependent normal factor and the
unchanged standard Gaussian tangent law.

No translated-raw or separately normalized physical law is used.
-/

namespace VPSP.N1AffineActualPosteriorProductFactorization20260924

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2AffineSheetGeometry
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Transport a pulled-back density through a measurable map. -/
private theorem map_withDensity_comp
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (mu : Measure A) (f : A → B) (w : B → ℝ≥0∞)
    (hf : Measurable f) (hw : Measurable w) :
    Measure.map f (mu.withDensity (fun x => w (f x))) =
      (Measure.map f mu).withDensity w := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hs.preimage hf)]
  rw [withDensity_apply w hs, ← lintegral_indicator hs w]
  rw [← lintegral_indicator (hs.preimage hf) (fun x => w (f x))]
  rw [lintegral_map (hw.indicator hs) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s <;> simp [Set.indicator, hx]

private theorem affinePriorDensity_pairToPlane (p : ℝ × ℝ) :
    standardGaussianDensity p = ENNReal.ofReal
      (standardGaussianNormalizingConstant 2 *
        affineSheetNSRSSkeleton.gaussianWeight (pairToPlane p)) := by
  unfold standardGaussianDensity standardGaussianNormalizingConstant
    NSRSFibreSkeleton.gaussianWeight radiusSquared
  rw [norm_sq_pairToPlane p.1 p.2]
  congr 2
  norm_num

/-- The registered standard Gaussian prior, in the unsheared global
normal/tangent coordinate, is the product of two standard real Gaussians. -/
theorem map_affineSheetGlobalProductCoordinate_standardGaussianPrior :
    Measure.map affineSheetGlobalProductCoordinate affineSheetStandardGaussianPrior =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hpair : Measure.map pairToPlane standardGaussianMeasure =
      affineSheetStandardGaussianPrior := by
    unfold standardGaussianMeasure affineSheetStandardGaussianPrior
      gaussianDensityPrior
    have hdensity : standardGaussianDensity = fun p => ENNReal.ofReal
        (standardGaussianNormalizingConstant 2 *
          affineSheetNSRSSkeleton.gaussianWeight (pairToPlane p)) := by
      funext p
      exact affinePriorDensity_pairToPlane p
    rw [hdensity]
    let w : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal
      (standardGaussianNormalizingConstant 2 *
        affineSheetNSRSSkeleton.gaussianWeight x)
    have hw : Measurable w := ((measurable_const.mul
      (VPSP.P2NSRSClosedGridTaylor.measurable_gaussianWeight
        affineSheetNSRSSkeleton)).ennreal_ofReal)
    change Measure.map pairToPlane
      (volume.withDensity (fun p => w (pairToPlane p))) = volume.withDensity w
    rw [map_withDensity_comp volume pairToPlane w
      measurableEmbedding_pairToPlane.measurable hw]
    rw [measurePreserving_pairToPlane.map_eq]
  rw [← hpair, Measure.map_map
    continuous_affineSheetGlobalProductCoordinate.measurable
    measurableEmbedding_pairToPlane.measurable]
  have hcomp : affineSheetGlobalProductCoordinate ∘ pairToPlane =
      (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
    funext p
    ext <;> simp [affineSheetGlobalProductCoordinate, planeToPair_pairToPlane]
  rw [hcomp, standardGaussianMeasure_eq_prod]
  exact Measure.prod_swap

/-- The exact one-dimensional normal factor.  Its normalization is inherited
from the same full evidence appearing in the genuine ambient posterior. -/
def affineActualNormalPosteriorFactor (epsilon : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).withDensity (fun a => ENNReal.ofReal
    (residualPosteriorWeight affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon
      (affineSheetGlobalProductCoordinateInv (a, 0))))

theorem measurable_affineActualNormalPosteriorDensity (epsilon : ℝ) :
    Measurable (fun a => ENNReal.ofReal
      (residualPosteriorWeight affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        (affineSheetGlobalProductCoordinateInv (a, 0)))) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  exact ((measurable_residualPosteriorWeight affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetStandardGaussianPrior epsilon).comp
      ((contDiff_pairToPlane.continuous.comp continuous_swap).comp
        (continuous_id.prodMk continuous_const)).measurable).ennreal_ofReal

/-- Literal residual audit: in global physical coordinates the residual is
`scalarToLine a`, hence it is independent of the tangent coordinate. -/
theorem affineSheet_residual_globalInv (a t : ℝ) :
    affineSheetNSRSSkeleton.residual
        (affineSheetGlobalProductCoordinateInv (a, t)) = scalarToLine a := by
  change affineSheetPlaneForward (affineSheetGlobalProductCoordinateInv (a, t)) -
      affineSheetPlaneTarget = scalarToLine a
  apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
  ext i
  fin_cases i
  simp [affineSheetPlaneForward, affineSheetPlaneTarget,
    affineSheetGlobalProductCoordinateInv, planeToPair_pairToPlane,
    affineSheetForward, scalarToLine]

theorem residualPosteriorWeight_globalInv_tangent_independent
    (epsilon a t : ℝ) :
    residualPosteriorWeight affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        (affineSheetGlobalProductCoordinateInv (a, t)) =
      residualPosteriorWeight affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        (affineSheetGlobalProductCoordinateInv (a, 0)) := by
  unfold residualPosteriorWeight residualGaussianLikelihood residualEnergy
  rw [affineSheet_residual_globalInv a t, affineSheet_residual_globalInv a 0]

/-- Exact measure-level factorization of the genuine complete posterior in
the global physical/product coordinate. -/
theorem map_actualResidualPosterior_eq_normal_prod_tangent
    {epsilon : ℝ} (_hepsilon : 0 < epsilon) :
    Measure.map affineSheetGlobalProductCoordinate
        (residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon) =
      (affineActualNormalPosteriorFactor epsilon).prod (gaussianReal 0 1) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  let w : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (residualPosteriorWeight affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon
      (affineSheetGlobalProductCoordinateInv (p.1, 0)))
  have hw : Measurable w :=
    (measurable_affineActualNormalPosteriorDensity epsilon).comp measurable_fst
  have hdensity : (fun z => ENNReal.ofReal
      (residualPosteriorWeight affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon z)) =
      fun z => w (affineSheetGlobalProductCoordinate z) := by
    funext z
    unfold w
    rw [← residualPosteriorWeight_globalInv_tangent_independent epsilon
      (affineSheetGlobalProductCoordinate z).1
      (affineSheetGlobalProductCoordinate z).2]
    rw [affineSheetGlobalProductCoordinate_left_inv]
  unfold residualPosteriorMeasure
  rw [hdensity, map_withDensity_comp _ _ _
    continuous_affineSheetGlobalProductCoordinate.measurable hw]
  rw [map_affineSheetGlobalProductCoordinate_standardGaussianPrior]
  exact (prod_withDensity_left
    (measurable_affineActualNormalPosteriorDensity epsilon)).symm

/-- The normal factor is itself a probability measure; its unit mass follows
from the full posterior normalization, not from a cellwise or raw normalizer. -/
theorem affineActualNormalPosteriorFactor_univ
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineActualNormalPosteriorFactor epsilon Set.univ = 1 := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  have hpost : IsProbabilityMeasure
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  have hmap : IsProbabilityMeasure
      (Measure.map affineSheetGlobalProductCoordinate
        (residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon)) :=
    Measure.isProbabilityMeasure_map
      continuous_affineSheetGlobalProductCoordinate.measurable.aemeasurable
  calc
    affineActualNormalPosteriorFactor epsilon Set.univ =
        affineActualNormalPosteriorFactor epsilon Set.univ * 1 := by simp
    _ = ((affineActualNormalPosteriorFactor epsilon).prod
          (gaussianReal 0 1)) Set.univ := by
      rw [Measure.prod_apply MeasurableSet.univ]
      simp
    _ = (Measure.map affineSheetGlobalProductCoordinate
          (residualPosteriorMeasure affineSheetNSRSSkeleton
            affineSheetStandardGaussianPrior epsilon)) Set.univ := by
      rw [map_actualResidualPosterior_eq_normal_prod_tangent hepsilon]
    _ = 1 := hmap.measure_univ

instance affineActualNormalPosteriorFactor_isProbability
    {epsilon : ℝ} [Fact (0 < epsilon)] :
    IsProbabilityMeasure (affineActualNormalPosteriorFactor epsilon) :=
  ⟨affineActualNormalPosteriorFactor_univ (Fact.out : 0 < epsilon)⟩

/-- The tangent marginal of the actual posterior is exactly standard
Gaussian, for every positive noise level. -/
theorem map_tangent_actualResidualPosterior
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Measure.map (fun z : Plane => (affineSheetGlobalProductCoordinate z).2)
        (residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon) = gaussianReal 0 1 := by
  letI : Fact (0 < epsilon) := ⟨hepsilon⟩
  rw [show (fun z : Plane => (affineSheetGlobalProductCoordinate z).2) =
      Prod.snd ∘ affineSheetGlobalProductCoordinate by rfl]
  rw [← Measure.map_map measurable_snd
    continuous_affineSheetGlobalProductCoordinate.measurable]
  rw [map_actualResidualPosterior_eq_normal_prod_tangent hepsilon,
    Measure.map_snd_prod]
  simp

/-- Exact epsilon-uniform tangent-tail identity. -/
theorem actualResidualPosterior_tangentTail_eq_standardGaussian
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (R : ℝ) :
    residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        {z | R ≤ |(affineSheetGlobalProductCoordinate z).2|} =
      gaussianReal 0 1 {t | R ≤ |t|} := by
  have hS : MeasurableSet {t : ℝ | R ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  let f : Plane → ℝ := Prod.snd ∘ affineSheetGlobalProductCoordinate
  calc
    residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon {z | R ≤ |f z|} =
      Measure.map f
        (residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon) {t | R ≤ |t|} := by
        simpa [f, Function.comp_def] using (Measure.map_apply
          ((continuous_snd.comp
            continuous_affineSheetGlobalProductCoordinate).measurable) hS).symm
    _ = gaussianReal 0 1 {t | R ≤ |t|} := by
      rw [show f = fun z : Plane =>
        (affineSheetGlobalProductCoordinate z).2 by rfl,
        map_tangent_actualResidualPosterior hepsilon]

/-- Uniform tightness of the tangent tails, simultaneously over every
positive noise level. -/
theorem exists_uniform_actualResidualPosterior_tangentTail_lt
    {delta : ℝ≥0∞} (hdelta : 0 < delta) :
    ∃ N : ℕ, ∀ {epsilon : ℝ}, 0 < epsilon →
      residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon
          {z | (N : ℝ) ≤ |(affineSheetGlobalProductCoordinate z).2|} < delta := by
  let tails : ℕ → Set ℝ := fun N => {t | (N : ℝ) ≤ |t|}
  have hmeas : ∀ N, MeasurableSet (tails N) := fun N =>
    measurableSet_le measurable_const continuous_abs.measurable
  have hanti : Antitone tails := by
    intro i j hij t ht
    change (i : ℝ) ≤ |t|
    change (j : ℝ) ≤ |t| at ht
    exact le_trans (by exact_mod_cast hij) ht
  have hinter : (⋂ N, tails N) = (∅ : Set ℝ) := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨t, ht⟩
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    exact (not_le_of_gt (by exact_mod_cast hN)) (Set.mem_iInter.1 ht N)
  have htend : Tendsto (fun N => gaussianReal 0 1 (tails N)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (μ := gaussianReal 0 1) (fun N => (hmeas N).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter] at h
    simpa only [measure_empty, Function.comp_def] using h
  have hev : ∀ᶠ N in atTop, gaussianReal 0 1 (tails N) < delta :=
    (tendsto_order.1 htend).2 delta hdelta
  rcases (eventually_atTop.1 hev) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro epsilon hepsilon
  rw [actualResidualPosterior_tangentTail_eq_standardGaussian hepsilon]
  exact hN N le_rfl

end
end VPSP.N1AffineActualPosteriorProductFactorization20260924

#print axioms VPSP.N1AffineActualPosteriorProductFactorization20260924.map_affineSheetGlobalProductCoordinate_standardGaussianPrior
#print axioms VPSP.N1AffineActualPosteriorProductFactorization20260924.affineSheet_residual_globalInv
#print axioms VPSP.N1AffineActualPosteriorProductFactorization20260924.map_actualResidualPosterior_eq_normal_prod_tangent
#print axioms VPSP.N1AffineActualPosteriorProductFactorization20260924.map_tangent_actualResidualPosterior
#print axioms VPSP.N1AffineActualPosteriorProductFactorization20260924.exists_uniform_actualResidualPosterior_tangentTail_lt
