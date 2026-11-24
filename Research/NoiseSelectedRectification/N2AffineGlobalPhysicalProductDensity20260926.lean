import Research.NoiseSelectedRectification.N1AffineActualPosteriorProductFactorization20260924
import Research.NoiseSelectedRectification.N2NearLevelCanonicalSubcellCOVAssembly20260926
import Research.NoiseSelectedRectification.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
import Research.NoiseSelectedRectification.N2AffineSelectedGlobalCoordinateAllocation20260926
import Research.NoiseSelectedRectification.N2CommonFrameDisjointProductBudget20260926

/-!
The literal affine Gaussian prior multiplied by its full residual likelihood
has an exact global normal-by-physical-tangent product density.  Restriction
to an actual promoted selected physical cell is made by its exact preimage
under the same global coordinate; no selected-chart image is substituted.
-/

namespace VPSP.N2AffineGlobalPhysicalProductDensity20260926

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.N1AffineActualPosteriorProductFactorization20260924
open VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926
open VPSP.N2CommonFrameDisjointProductBudget20260926

noncomputable section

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

/-- The full, unnormalized normal evidence measure in absolute physical
normal position. Its tangent companion is the unchanged standard Gaussian. -/
def affineActualNormalLikelihoodFactor (epsilon : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).withDensity (fun a => ENNReal.ofReal
    (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon
      (affineSheetGlobalProductCoordinateInv (a, 0))))

/-- The normal density uses the absolute physical residual coordinate `a`.
In particular, there is no selected-cell base translation in this factor. -/
theorem affine_normalLikelihood_globalInv_eq_exp (epsilon a t : ℝ) :
    residualGaussianLikelihood affineSheetNSRSSkeleton epsilon
      (affineSheetGlobalProductCoordinateInv (a, t)) =
        Real.exp (-(a ^ 2) / (2 * epsilon ^ 2)) := by
  unfold residualGaussianLikelihood
  rw [show affineSheetNSRSSkeleton.residual
      (affineSheetGlobalProductCoordinateInv (a, t)) =
        VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine a from
    affineSheet_residual_globalInv a t]
  have hnorm : ‖VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine a‖ ^ 2 = a ^ 2 := by
    simp [VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine, EuclideanSpace.norm_eq,
      Real.sq_sqrt (sq_nonneg a)]
  rw [hnorm]

theorem affineActualNormalLikelihoodFactor_eq_expDensity (epsilon : ℝ) :
    affineActualNormalLikelihoodFactor epsilon =
      (gaussianReal 0 1).withDensity
        (fun a => ENNReal.ofReal (Real.exp (-(a ^ 2) / (2 * epsilon ^ 2)))) := by
  unfold affineActualNormalLikelihoodFactor
  congr 1
  funext a
  rw [affine_normalLikelihood_globalInv_eq_exp epsilon a 0]

private theorem measurable_normalLikelihoodDensity (epsilon : ℝ) :
    Measurable (fun a => ENNReal.ofReal
      (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon
        (affineSheetGlobalProductCoordinateInv (a, 0)))) := by
  exact ((continuous_residualGaussianLikelihood affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility epsilon).measurable.comp
      ((VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924.continuous_affineSheetGlobalProductCoordinateInv.comp
        (continuous_id.prodMk continuous_const)).measurable)).ennreal_ofReal

/-- Full Gaussian prior times the true finite-noise likelihood factors
exactly in the global `(normal, physical tangent)` coordinate. No cell or
posterior normalizer is used. -/
theorem map_affine_fullLikelihood_eq_normal_prod_physicalTangent
    (epsilon : ℝ) :
    Measure.map affineSheetGlobalProductCoordinate
      (affineSheetStandardGaussianPrior.withDensity (fun z => ENNReal.ofReal
        (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z))) =
      (affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1) := by
  let w : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon
      (affineSheetGlobalProductCoordinateInv (p.1, 0)))
  have hw : Measurable w :=
    (measurable_normalLikelihoodDensity epsilon).comp measurable_fst
  have hdensity : (fun z => ENNReal.ofReal
      (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)) =
      fun z => w (affineSheetGlobalProductCoordinate z) := by
    funext z
    unfold w
    unfold residualGaussianLikelihood
    rw [VPSP.N1AffineActualPosteriorProductFactorization20260924.affineSheet_residual_globalInv
      (affineSheetGlobalProductCoordinate z).1 0]
    rw [← VPSP.N1AffineActualPosteriorProductFactorization20260924.affineSheet_residual_globalInv
      (affineSheetGlobalProductCoordinate z).1
      (affineSheetGlobalProductCoordinate z).2]
    rw [affineSheetGlobalProductCoordinate_left_inv]
  rw [hdensity, map_withDensity_comp _ _ _
    continuous_affineSheetGlobalProductCoordinate.measurable hw]
  rw [map_affineSheetGlobalProductCoordinate_standardGaussianPrior]
  exact (prod_withDensity_left (measurable_normalLikelihoodDensity epsilon)).symm

/-- The same full law over one common Lebesgue normal × physical-tangent
frame. Both Gaussian PDF factors are evaluated at absolute physical
coordinates, so this density is shared by every selected cell. -/
theorem map_affine_fullLikelihood_eq_commonLebesgueDensity
    (epsilon : ℝ) :
    Measure.map affineSheetGlobalProductCoordinate
      (affineSheetStandardGaussianPrior.withDensity (fun z => ENNReal.ofReal
        (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z))) =
    ((volume : Measure ℝ).prod volume).withDensity
      (fun p : ℝ × ℝ =>
        (gaussianPDF 0 1 p.1 * ENNReal.ofReal
          (Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2)))) *
          gaussianPDF 0 1 p.2) := by
  rw [map_affine_fullLikelihood_eq_normal_prod_physicalTangent,
    affineActualNormalLikelihoodFactor_eq_expDensity]
  have hnormal : Measurable (fun a : ℝ => ENNReal.ofReal
      (Real.exp (-(a ^ 2) / (2 * epsilon ^ 2)))) := by fun_prop
  rw [gaussianReal_of_var_ne_zero (μ := 0) (v := 1) (by norm_num)]
  rw [← withDensity_mul (volume : Measure ℝ) (measurable_gaussianPDF 0 1) hnormal]
  exact prod_withDensity
    ((measurable_gaussianPDF 0 1).mul hnormal)
    (measurable_gaussianPDF 0 1)

/-- Exact global-coordinate trace of the actual selected physical cell. -/
def affineActualSelectedCellTrace
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  affineSheetGlobalProductCoordinateInv ⁻¹'
    nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

/-- The genuine selected physical cell has exactly the product-measure mass
of its own global-coordinate trace. This trace is generally not a cylinder. -/
theorem affine_actualSelectedCell_fullLikelihood_eq_product_trace
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (epsilon : ℝ) :
    (affineSheetStandardGaussianPrior.withDensity (fun z => ENNReal.ofReal
      (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)))
      (nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) =
    ((affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1))
      (affineActualSelectedCellTrace hnonescape hne n) := by
  let C := nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let E := affineActualSelectedCellTrace hnonescape hne n
  have hC : MeasurableSet C :=
    measurableSet_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne n
  have hE : MeasurableSet E :=
    hC.preimage
      VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924.continuous_affineSheetGlobalProductCoordinateInv.measurable
  have hpre : affineSheetGlobalProductCoordinate ⁻¹' E = C := by
    ext z
    exact Iff.trans (show affineSheetGlobalProductCoordinateInv
      (affineSheetGlobalProductCoordinate z) ∈ C ↔ z ∈ C by
        rw [affineSheetGlobalProductCoordinate_left_inv]) Iff.rfl
  rw [← map_affine_fullLikelihood_eq_normal_prod_physicalTangent epsilon]
  rw [Measure.map_apply continuous_affineSheetGlobalProductCoordinate.measurable hE,
    hpre]

/-- The same identity displayed as the literal likelihood integral against
the registered Gaussian prior on the actual selected physical cell. -/
theorem lintegral_affine_actualSelectedCell_likelihood_eq_product_trace
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (epsilon : ℝ) :
    (∫⁻ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      ENNReal.ofReal (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
        ∂affineSheetStandardGaussianPrior) =
    ((affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1))
      (affineActualSelectedCellTrace hnonescape hne n) := by
  have hC : MeasurableSet (nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :=
    measurableSet_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne n
  rw [← affine_actualSelectedCell_fullLikelihood_eq_product_trace
    hnonescape hne n epsilon]
  exact (withDensity_apply _ hC).symm

/-- The exact selected-cell likelihood is a set integral over the *same*
Lebesgue normal × physical-tangent frame used by the disjoint-product budget.
Its domain is the actual cell trace; no cylinder hypothesis is imposed. -/
theorem lintegral_affine_actualSelectedCell_eq_commonLebesgueProduct
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (epsilon : ℝ) :
    (∫⁻ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      ENNReal.ofReal (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
        ∂affineSheetStandardGaussianPrior) =
    ∫⁻ p in affineActualSelectedCellTrace hnonescape hne n,
      (gaussianPDF 0 1 p.1 * ENNReal.ofReal
        (Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2)))) *
        gaussianPDF 0 1 p.2 ∂((volume : Measure ℝ).prod volume) := by
  have hE : MeasurableSet (affineActualSelectedCellTrace hnonescape hne n) :=
    (measurableSet_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne n).preimage
      VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924.continuous_affineSheetGlobalProductCoordinateInv.measurable
  rw [lintegral_affine_actualSelectedCell_likelihood_eq_product_trace
    hnonescape hne n epsilon]
  have hcommon := map_affine_fullLikelihood_eq_commonLebesgueDensity epsilon
  rw [map_affine_fullLikelihood_eq_normal_prod_physicalTangent] at hcommon
  rw [hcommon]
  exact withDensity_apply _ hE

def affineCommonRealDensity (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (gaussianPDFReal 0 1 p.1 *
    Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2))) *
    gaussianPDFReal 0 1 p.2

theorem affineCommonRealDensity_nonneg (epsilon : ℝ) (p : ℝ × ℝ) :
    0 ≤ affineCommonRealDensity epsilon p := by
  unfold affineCommonRealDensity
  exact mul_nonneg
    (mul_nonneg (gaussianPDFReal_nonneg 0 1 p.1) (Real.exp_nonneg _))
    (gaussianPDFReal_nonneg 0 1 p.2)

theorem ofReal_affineCommonRealDensity (epsilon : ℝ) (p : ℝ × ℝ) :
    ENNReal.ofReal (affineCommonRealDensity epsilon p) =
      (gaussianPDF 0 1 p.1 * ENNReal.ofReal
        (Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2)))) *
        gaussianPDF 0 1 p.2 := by
  unfold affineCommonRealDensity gaussianPDF
  rw [ENNReal.ofReal_mul (mul_nonneg (gaussianPDFReal_nonneg 0 1 p.1)
    (Real.exp_nonneg _)), ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 p.1)]

theorem integrable_affineCommonRealDensity (epsilon : ℝ) :
    Integrable (affineCommonRealDensity epsilon)
      ((volume : Measure ℝ).prod volume) := by
  have hnormal : Integrable
      (fun a : ℝ => gaussianPDFReal 0 1 a *
        Real.exp (-(a ^ 2) / (2 * epsilon ^ 2))) volume := by
    apply Integrable.mono' (integrable_gaussianPDFReal 0 1)
    · fun_prop
    · filter_upwards [] with a
      have hle : Real.exp (-(a ^ 2) / (2 * epsilon ^ 2)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (gaussianPDFReal_nonneg 0 1 a) (Real.exp_nonneg _))]
      simpa using mul_le_mul_of_nonneg_left hle (gaussianPDFReal_nonneg 0 1 a)
  change Integrable (fun p : ℝ × ℝ =>
    (gaussianPDFReal 0 1 p.1 *
      Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2))) *
      gaussianPDFReal 0 1 p.2) ((volume : Measure ℝ).prod volume)
  exact hnormal.mul_prod (integrable_gaussianPDFReal 0 1)

/-- Real Bochner form matching the common-frame countable budget exactly:
the actual selected physical-cell likelihood equals the integral of one
shared product density over its actual disjoint global-coordinate trace. -/
theorem integral_affine_actualSelectedCell_eq_commonLebesgueProduct
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) =
    ∫ p in affineActualSelectedCellTrace hnonescape hne n,
      affineCommonRealDensity epsilon p ∂((volume : Measure ℝ).prod volume) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  let C := nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let E := affineActualSelectedCellTrace hnonescape hne n
  have hleft : IntegrableOn
      (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon) C
      affineSheetStandardGaussianPrior := by
    have h := VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood
      affineSheetStandardGaussianPrior
      (VPSP.P2NSRSPromotedComplementTail.measurable_residualEnergy
        affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
      (VPSP.P2NSRSPromotedComplementTail.residualEnergy_nonneg
        affineSheetNSRSSkeleton) hepsilon
    rw [← VPSP.P2NSRSPromotedComplementTail.residualGaussianLikelihood_eq_energyGapLikelihood]
      at h
    exact h.integrableOn
  have hright : IntegrableOn (affineCommonRealDensity epsilon) E
      ((volume : Measure ℝ).prod volume) :=
    (integrable_affineCommonRealDensity epsilon).integrableOn
  have hleft0 : 0 ≤ᵐ[affineSheetStandardGaussianPrior.restrict C]
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon :=
    Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hright0 : 0 ≤ᵐ[((volume : Measure ℝ).prod volume).restrict E]
      affineCommonRealDensity epsilon :=
    Filter.Eventually.of_forall (affineCommonRealDensity_nonneg epsilon)
  apply (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae hleft0) (integral_nonneg_of_ae hright0)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hleft hleft0,
    ofReal_integral_eq_lintegral_ofReal hright hright0]
  simpa only [ofReal_affineCommonRealDensity] using
    lintegral_affine_actualSelectedCell_eq_commonLebesgueProduct
      hnonescape hne n epsilon

theorem affineActualSelectedCellTrace_eq_globalCell
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affineActualSelectedCellTrace hnonescape hne n =
      affineSelectedGlobalCell hnonescape hne n := by
  ext p
  constructor
  · intro hp
    exact ⟨affineSheetGlobalProductCoordinateInv p, hp,
      affineSheetGlobalProductCoordinate_right_inv p⟩
  · rintro ⟨z, hz, rfl⟩
    change affineSheetGlobalProductCoordinateInv
      (affineSheetGlobalProductCoordinate z) ∈
        nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    rw [affineSheetGlobalProductCoordinate_left_inv]
    exact hz

private theorem gaussianPDFReal_standard_le_at_zero (a : ℝ) :
    gaussianPDFReal 0 1 a ≤ gaussianPDFReal 0 1 0 := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one]
  have hexp : Real.exp (-a ^ 2 / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg a))
      (by positivity)
  simpa using mul_le_mul_of_nonneg_left hexp
    (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))

private theorem affineCommonRealDensity_le_commonEnvelope
    {epsilon : ℝ} (_hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    affineCommonRealDensity epsilon p ≤
      Real.exp (-‖p.1 - (0 : ℝ)‖ ^ 2 / (2 * epsilon ^ 2)) *
        (gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 p.2) := by
  have hpdf := gaussianPDFReal_standard_le_at_zero p.1
  have hnormal : 0 ≤ Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2)) :=
    Real.exp_nonneg _
  have htangent : 0 ≤ gaussianPDFReal 0 1 p.2 :=
    gaussianPDFReal_nonneg 0 1 p.2
  have hmul : (gaussianPDFReal 0 1 p.1 *
      Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2))) *
      gaussianPDFReal 0 1 p.2 ≤
      (gaussianPDFReal 0 1 0 *
        Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2))) *
        gaussianPDFReal 0 1 p.2 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpdf hnormal) htangent
  simpa only [affineCommonRealDensity, sub_zero, Real.norm_eq_abs, sq_abs]
    using hmul.trans_eq (by ring)

/-- One shared physical product envelope bounds the *sum over all actual
selected affine cells*. The bound is order `epsilon`; it is a total budget,
not a uniform finite-head tail estimate. -/
theorem tsum_affine_actualSelectedCell_likelihood_le_noise_budget
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' n, ∫ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) ≤
      epsilon * (∫ a : ℝ, Real.exp (-‖a‖ ^ 2 / 2)) *
        gaussianPDFReal 0 1 0 := by
  let C : ℕ → Set (ℝ × ℝ) :=
    affineActualSelectedCellTrace hnonescape hne
  let G : ℝ → ℝ := fun t => gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 t
  have hfamily : C = affineSelectedGlobalCell hnonescape hne := by
    funext n
    exact affineActualSelectedCellTrace_eq_globalCell hnonescape hne n
  have hC : ∀ n, MeasurableSet (C n) := by
    rw [hfamily]
    exact measurableSet_affineSelectedGlobalCell hnonescape hne
  have hdis : Pairwise (Function.onFun Disjoint C) := by
    rw [hfamily]
    exact pairwiseDisjoint_affineSelectedGlobalCell hnonescape hne
  have hG : IntegrableOn G Set.univ volume := by
    simpa only [IntegrableOn, Measure.restrict_univ, G] using
      ((integrable_gaussianPDFReal 0 1).const_mul
        (gaussianPDFReal 0 1 0))
  have hG0 : ∀ t, 0 ≤ G t := fun t =>
    mul_nonneg (gaussianPDFReal_nonneg 0 1 0)
      (gaussianPDFReal_nonneg 0 1 t)
  have hbase : (⋃ n, C n) ⊆ Set.univ ×ˢ (Set.univ : Set ℝ) := by
    intro p hp
    simp
  have hbudget := tsum_disjoint_curvedImage_density_le_full_tangent_charge
    C hC hdis Set.univ MeasurableSet.univ G hG hG0 hbase
    (fun _ => affineCommonRealDensity epsilon)
    (fun _ => (integrable_affineCommonRealDensity epsilon).integrableOn)
    (fun _ => affineCommonRealDensity_nonneg epsilon)
    0 hepsilon
    (fun n p hp => affineCommonRealDensity_le_commonEnvelope hepsilon p)
  have hmass : (∑' n, ∫ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) =
      ∑' n, ∫ p in C n, affineCommonRealDensity epsilon p
        ∂((volume : Measure ℝ).prod volume) := by
    apply tsum_congr
    intro n
    exact integral_affine_actualSelectedCell_eq_commonLebesgueProduct
      hnonescape hne n hepsilon
  rw [hmass]
  have hGval : (∫ t in (Set.univ : Set ℝ), G t) =
      gaussianPDFReal 0 1 0 := by
    simp only [setIntegral_univ, G, integral_const_mul]
    rw [integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) (by norm_num)]
    ring
  rw [hGval] at hbudget
  simpa only [Module.finrank_self, pow_one, setIntegral_univ] using hbudget

end
end VPSP.N2AffineGlobalPhysicalProductDensity20260926

#print axioms VPSP.N2AffineGlobalPhysicalProductDensity20260926.map_affine_fullLikelihood_eq_normal_prod_physicalTangent
#print axioms VPSP.N2AffineGlobalPhysicalProductDensity20260926.affineActualNormalLikelihoodFactor_eq_expDensity
#print axioms VPSP.N2AffineGlobalPhysicalProductDensity20260926.map_affine_fullLikelihood_eq_commonLebesgueDensity
#print axioms VPSP.N2AffineGlobalPhysicalProductDensity20260926.affine_actualSelectedCell_fullLikelihood_eq_product_trace
#print axioms VPSP.N2AffineGlobalPhysicalProductDensity20260926.lintegral_affine_actualSelectedCell_likelihood_eq_product_trace
#print axioms VPSP.N2AffineGlobalPhysicalProductDensity20260926.lintegral_affine_actualSelectedCell_eq_commonLebesgueProduct
#print axioms VPSP.N2AffineGlobalPhysicalProductDensity20260926.integral_affine_actualSelectedCell_eq_commonLebesgueProduct
#print axioms VPSP.N2AffineGlobalPhysicalProductDensity20260926.tsum_affine_actualSelectedCell_likelihood_le_noise_budget
