import Research.NoiseSelectedRectification.N2PeriodicExplicitPlaneAtlasBridge20260927
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionRescaledSheet
import Research.NoiseSelectedRectification.P2NSRSGaussianPriorCompatibility

/-! First-order actual Gaussian-prior cell coefficients for the separate
explicit periodic Plane allocation. -/

namespace VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927

open Filter MeasureTheory Set Topology
open VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- Actual likelihood mass of one explicit Plane cell under the normalized
standard Gaussian prior. -/
def periodicExplicitGaussianCellMass (epsilon : ℝ) (i : ℕ) : ℝ :=
  ∫ x in periodicExplicitPlaneCell 0 i,
    residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)

/-- Restricted Euclidean-to-product transport for the *same* explicit cell. -/
theorem periodicExplicitPlaneCell_volumeKernel_eq_P1Cell
    (epsilon : ℝ) (i : ℕ) :
    (∫ x in periodicExplicitPlaneCell 0 i,
      periodicNSRSSkeleton.gaussianWeight x *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
      ∫ z in periodicTubeCell 0 i,
        periodicPosteriorDensity epsilon z ∂volume := by
  let region := periodicExplicitPlaneCell 0 i
  let f : Plane → ℝ := fun x => periodicNSRSSkeleton.gaussianWeight x *
    residualGaussianLikelihood periodicNSRSSkeleton epsilon x
  have hregion : MeasurableSet region := measurableSet_periodicExplicitPlaneCell 0 i
  have hcov := measurePreserving_pairToPlane.integral_comp
    measurableEmbedding_pairToPlane (region.indicator f)
  have hpre : MeasurableSet (pairToPlane ⁻¹' region) :=
    hregion.preimage measurableEmbedding_pairToPlane.measurable
  calc
    (∫ x in region, f x ∂volume) =
        ∫ x : Plane, region.indicator f x ∂volume :=
      (integral_indicator hregion).symm
    _ = ∫ z : ℝ × ℝ, region.indicator f (pairToPlane z) ∂volume := hcov.symm
    _ = ∫ z : ℝ × ℝ,
        (pairToPlane ⁻¹' region).indicator (fun z => f (pairToPlane z)) z ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : pairToPlane z ∈ region <;> simp [Set.indicator, hz]
    _ = ∫ z in pairToPlane ⁻¹' region, f (pairToPlane z) ∂volume :=
      integral_indicator hpre
    _ = ∫ z in periodicTubeCell 0 i,
        periodicPosteriorDensity epsilon z ∂volume := by
      have hset : pairToPlane ⁻¹' region = periodicTubeCell 0 i := by
        ext z
        simp [region, periodicExplicitPlaneCell, planeToPair_pairToPlane]
      rw [hset]
      apply setIntegral_congr_fun (measurableSet_periodicTubeCell 0 i)
      intro z hz
      exact periodicNSRS_volumeKernel_pairToPlane epsilon z

/-- The cell integral is the genuine Gaussian-prior likelihood integral,
including the common normalizing constant. -/
theorem periodicExplicitGaussianCellMass_eq_P1Cell (epsilon : ℝ) (i : ℕ) :
    periodicExplicitGaussianCellMass epsilon i =
      standardGaussianNormalizingConstant 2 *
        ∫ z in periodicTubeCell 0 i, periodicPosteriorDensity epsilon z ∂volume := by
  let prior := standardGaussianDensityPriorCompatibility periodicNSRSSkeleton
  have hprior := prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
    (periodicExplicitPlaneCell 0 i) (measurableSet_periodicExplicitPlaneCell 0 i) epsilon
  have hc : prior.normalizingConstant = standardGaussianNormalizingConstant 2 := rfl
  rw [hc] at hprior
  unfold periodicExplicitGaussianCellMass
  rw [hprior]
  calc
    (∫ x in periodicExplicitPlaneCell 0 i,
      (standardGaussianNormalizingConstant 2 * periodicNSRSSkeleton.gaussianWeight x) *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
        standardGaussianNormalizingConstant 2 *
          ∫ x in periodicExplicitPlaneCell 0 i,
            periodicNSRSSkeleton.gaussianWeight x *
              residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun (measurableSet_periodicExplicitPlaneCell 0 i)
      intro x hx
      ring
    _ = _ := by rw [periodicExplicitPlaneCell_volumeKernel_eq_P1Cell]

/-- The first-order Gaussian coefficient of the physical sheet cell. -/
def periodicExplicitFirstOrderCoefficient (i : ℕ) : ℝ :=
  if i = 0 then standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume else 0

theorem periodicExplicitGaussianSheetCell_firstOrder_tendsto :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ * periodicExplicitGaussianCellMass epsilon 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (periodicExplicitFirstOrderCoefficient 0)) := by
  have hlimit := (periodicSheetRescaledDensity_integral_tendsto.const_mul
    (standardGaussianNormalizingConstant 2))
  have hidentity : (fun epsilon : ℝ =>
      epsilon⁻¹ * periodicExplicitGaussianCellMass epsilon 0) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, periodicSheetRescaledDensity epsilon p ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [periodicExplicitGaussianCellMass_eq_P1Cell,
      show periodicTubeCell 0 0 = periodicSheetTube by rfl,
      periodicSheetTube_integral_eq_epsilon_mul_periodicSheetRescaledDensity hpos]
    field_simp [ne_of_gt hpos]
  simpa [periodicExplicitFirstOrderCoefficient] using hlimit.congr' hidentity.symm

/-- Every fixed isolated box has zero coefficient at the sheet's first-order
scale. Its nonzero second-order coefficient is a separate DCT target. -/
theorem periodicExplicitGaussianIsolatedCell_firstOrder_tendsto_zero (i : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      epsilon⁻¹ * periodicExplicitGaussianCellMass epsilon (i + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hwhole := inv_mul_periodicPosteriorDensity_iUnion_isolatedTubes_mass_tendsto_zero
  have hscaled := hwhole.const_mul (standardGaussianNormalizingConstant 2)
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ epsilon⁻¹ * periodicExplicitGaussianCellMass epsilon (i + 1) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    rw [periodicExplicitGaussianCellMass_eq_P1Cell]
    exact mul_nonneg (inv_nonneg.mpr hepsilon.le)
      (mul_nonneg (standardGaussianNormalizingConstant_pos 2).le
        (integral_nonneg fun z => periodicPosteriorDensity_nonneg epsilon z))
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon⁻¹ * periodicExplicitGaussianCellMass epsilon (i + 1) ≤
        standardGaussianNormalizingConstant 2 *
          (epsilon⁻¹ *
            ∫ z in (⋃ j : ℕ, periodicIsolatedTube (periodicIsolatedIndex j)),
              periodicPosteriorDensity epsilon z ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hcell : periodicTubeCell 0 (i + 1) =
        periodicIsolatedTube (periodicIsolatedIndex i) := rfl
    have hsubset : periodicIsolatedTube (periodicIsolatedIndex i) ⊆
        ⋃ j : ℕ, periodicIsolatedTube (periodicIsolatedIndex j) := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨i, hz⟩
    have hmass :
        (∫ z in periodicIsolatedTube (periodicIsolatedIndex i),
          periodicPosteriorDensity epsilon z ∂volume) ≤
          ∫ z in (⋃ j : ℕ, periodicIsolatedTube (periodicIsolatedIndex j)),
            periodicPosteriorDensity epsilon z ∂volume := by
      apply setIntegral_mono_set (integrable_periodicPosteriorDensity epsilon).integrableOn
      · exact Filter.Eventually.of_forall fun z => periodicPosteriorDensity_nonneg epsilon z
      · exact Filter.Eventually.of_forall fun z hz => hsubset hz
    rw [periodicExplicitGaussianCellMass_eq_P1Cell, hcell]
    have hscale : 0 ≤ epsilon⁻¹ * standardGaussianNormalizingConstant 2 :=
      mul_nonneg (inv_nonneg.mpr hepsilon.le)
        (standardGaussianNormalizingConstant_pos 2).le
    nlinarith [mul_le_mul_of_nonneg_left hmass hscale]
  have hlimit : Tendsto (fun epsilon : ℝ =>
      standardGaussianNormalizingConstant 2 *
        (epsilon⁻¹ *
          ∫ z in (⋃ j : ℕ, periodicIsolatedTube (periodicIsolatedIndex j)),
            periodicPosteriorDensity epsilon z ∂volume))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hscaled
  exact squeeze_zero' hnonneg hupper hlimit

/-- The same explicit allocation's first-order coefficients conserve the
true total leading Gaussian evidence coefficient. -/
theorem periodicExplicitFirstOrderCoefficient_hasSum :
    HasSum periodicExplicitFirstOrderCoefficient
      (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume) := by
  change HasSum (fun i : ℕ => if i = 0 then
      standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume else 0) _
  exact hasSum_ite_eq (0 : ℕ)
    (standardGaussianNormalizingConstant 2 *
      ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)

/-- Every cell of the same explicit allocation has its actual first-order
Gaussian-prior likelihood limit. -/
theorem periodicExplicitGaussianCell_firstOrder_tendsto (i : ℕ) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ * periodicExplicitGaussianCellMass epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (periodicExplicitFirstOrderCoefficient i)) := by
  cases i with
  | zero => exact periodicExplicitGaussianSheetCell_firstOrder_tendsto
  | succ i =>
      simpa [periodicExplicitFirstOrderCoefficient] using
        periodicExplicitGaussianIsolatedCell_firstOrder_tendsto_zero i

/-- The global actual Gaussian-prior evidence has the sum of the same-cell
first-order coefficients as its leading coefficient. -/
theorem periodicExplicitGaussianEvidence_firstOrder_tendsto_coefficientSum :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) := by
  have hlimit := inv_mul_periodicEvidence_tendsto_periodicSheetRescaledLimit.const_mul
    (standardGaussianNormalizingConstant 2)
  have hidentity : (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2))
      = fun epsilon => standardGaussianNormalizingConstant 2 *
        (epsilon⁻¹ * periodicEvidence epsilon) := by
    funext epsilon
    rw [periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence]
    ring
  rw [hidentity]
  exact hlimit

/-- Genuine same-allocation cellwise limits, summable coefficients, and the
global evidence limit at the sheet's first-order scale. -/
theorem periodicExplicitGaussianFirstOrder_sameAllocation_conservation :
    (∀ i : ℕ,
      Tendsto (fun epsilon : ℝ => epsilon⁻¹ * periodicExplicitGaussianCellMass epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (periodicExplicitFirstOrderCoefficient i))) ∧
    HasSum periodicExplicitFirstOrderCoefficient
      (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume) ∧
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) :=
  ⟨periodicExplicitGaussianCell_firstOrder_tendsto,
    periodicExplicitFirstOrderCoefficient_hasSum,
    periodicExplicitGaussianEvidence_firstOrder_tendsto_coefficientSum⟩

end
end VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927

#print axioms VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927.periodicExplicitPlaneCell_volumeKernel_eq_P1Cell
#print axioms VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927.periodicExplicitGaussianCellMass_eq_P1Cell
#print axioms VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927.periodicExplicitGaussianSheetCell_firstOrder_tendsto
#print axioms VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927.periodicExplicitGaussianIsolatedCell_firstOrder_tendsto_zero
#print axioms VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927.periodicExplicitFirstOrderCoefficient_hasSum
#print axioms VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927.periodicExplicitGaussianCell_firstOrder_tendsto
#print axioms VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927.periodicExplicitGaussianEvidence_firstOrder_tendsto_coefficientSum
#print axioms VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927.periodicExplicitGaussianFirstOrder_sameAllocation_conservation
