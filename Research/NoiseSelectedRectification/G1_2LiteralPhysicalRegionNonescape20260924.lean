import Research.NoiseSelectedRectification.G2_2AffineSelectedSourceChoiceObstruction20260924
import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail

/-!
# Literal physical-region nonescape middleware

The canonical NSR-S complement estimate is currently tied to the sources
selected by the strict inverse-function construction.  This file separates
the analytic implication from that particular geometric producer.  A caller
supplies one literal physical region and proves that one residual sublevel is
contained in that same region.  The resulting residual barrier, Gaussian
pointwise bound, probability-integral bound, and rescaled tail all keep that
region literally unchanged.

The affine sheet is instantiated with the explicit unit tube already built
from ambient balls around its literal zero stratum.  This route does not
identify that tube with `canonicalPhysicalRegion`, does not construct a
reciprocal-grid canonical cell, and does not use a selected strict-IFT source.
-/

namespace VPSP.G1_2LiteralPhysicalRegionNonescape20260924

open Filter MeasureTheory Set Topology
open VPSP.P1EnergyGapComplement VPSP.P1EnergyGapPosteriorTail
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924

noncomputable section

/-- A geometric nonescape certificate for one named literal region and one
named level.  Unlike the canonical predicate, this interface contains no
chart selector or allocation constructor. -/
def HasLiteralNearLevelNonescapeAt
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (region : Set (NSRSAmbient d)) (level : ℝ) : Prop :=
  0 < level ∧ ∀ x : NSRSAmbient d,
    ‖data.residual x‖ < level → x ∈ region

/-- The existing canonical condition is one producer for the parameterized
literal-region interface.  This adapter changes neither its chosen level nor
its canonical region; it only forgets how that region was constructed. -/
theorem hasLiteralNearLevelNonescapeAt_canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner) :
    HasLiteralNearLevelNonescapeAt data
      (canonicalPhysicalRegion data hclean howner)
      (Classical.choose hnonescape) := by
  exact Classical.choose_spec hnonescape

/-- Outside the same literal region, the residual norm is at least the
declared nonescape level. -/
theorem residual_norm_lower_bound_outside_literalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    {region : Set (NSRSAmbient d)} {level : ℝ}
    (hnonescape : HasLiteralNearLevelNonescapeAt data region level)
    {x : NSRSAmbient d} (hx : x ∉ region) :
    level ≤ ‖data.residual x‖ := by
  apply le_of_not_gt
  intro hsmall
  exact hx (hnonescape.2 x hsmall)

/-- Squared residual barrier on the literal complement. -/
theorem residual_sq_lower_bound_outside_literalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    {region : Set (NSRSAmbient d)} {level : ℝ}
    (hnonescape : HasLiteralNearLevelNonescapeAt data region level)
    {x : NSRSAmbient d} (hx : x ∉ region) :
    level ^ 2 ≤ ‖data.residual x‖ ^ 2 := by
  exact (sq_le_sq₀ hnonescape.1.le (norm_nonneg _)).mpr
    (residual_norm_lower_bound_outside_literalRegion data hnonescape hx)

/-- The genuine residual-Gaussian likelihood is exponentially suppressed on
the complement of the very same literal region. -/
theorem residualGaussianLikelihood_le_outside_literalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    {region : Set (NSRSAmbient d)} {level epsilon : ℝ}
    (hnonescape : HasLiteralNearLevelNonescapeAt data region level)
    (hepsilon : 0 < epsilon) {x : NSRSAmbient d} (hx : x ∉ region) :
    residualGaussianLikelihood data epsilon x ≤
      Real.exp (-(level ^ 2 / (2 * epsilon ^ 2))) := by
  have henergy := residual_sq_lower_bound_outside_literalRegion data hnonescape hx
  have hdenom : 0 < 2 * epsilon ^ 2 := by positivity
  have hquot : level ^ 2 / (2 * epsilon ^ 2) ≤
      ‖data.residual x‖ ^ 2 / (2 * epsilon ^ 2) :=
    (div_le_div_iff_of_pos_right hdenom).2 henergy
  unfold residualGaussianLikelihood
  rw [neg_div]
  exact Real.exp_le_exp.mpr (neg_le_neg hquot)

/-- Under a probability prior, the literal complement likelihood integral
has the same exponential bound.  Measurability is requested only for the
named region actually integrated over. -/
theorem setIntegral_residualGaussianLikelihood_le_outside_literalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {region : Set (NSRSAmbient d)} (hregion : MeasurableSet region)
    {level epsilon : ℝ}
    (hnonescape : HasLiteralNearLevelNonescapeAt data region level)
    (hepsilon : 0 < epsilon) :
    (∫ x in regionᶜ, residualGaussianLikelihood data epsilon x ∂mu) ≤
      Real.exp (-(level ^ 2) / (2 * epsilon ^ 2)) := by
  rw [residualGaussianLikelihood_eq_energyGapLikelihood]
  apply setIntegral_energyGapLikelihood_le_gapExponential
  · exact measurable_residualEnergy data hclean
  · exact residualEnergy_nonneg data
  · exact hepsilon
  · exact hregion.compl
  · intro x hx
    exact residual_sq_lower_bound_outside_literalRegion data hnonescape hx

/-- Every fixed finite normal rescaling of the same complement integral
vanishes.  This is an analytic consequence of the literal residual barrier;
it supplies no local chart or charge identity. -/
theorem rescaled_setIntegral_literalRegion_complement_tendsto_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {region : Set (NSRSAmbient d)} (hregion : MeasurableSet region)
    {level : ℝ}
    (hnonescape : HasLiteralNearLevelNonescapeAt data region level)
    (q : ℕ) :
    Tendsto
      (fun epsilon : ℝ =>
        (∫ x in regionᶜ, residualGaussianLikelihood data epsilon x ∂mu) /
          epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htail := rescaled_energyGap_tail_tendsto_zero
    (sq_pos_of_pos hnonescape.1) q
  apply squeeze_zero'
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      apply div_nonneg
      · apply integral_nonneg_of_ae
        exact ae_restrict_of_ae (ae_of_all mu fun x =>
          (residualGaussianLikelihood_nonneg_le_one data hepsilon x).1)
      · exact (pow_pos hepsilon _).le)
    ?_ htail
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact div_le_div_of_nonneg_right
    (setIntegral_residualGaussianLikelihood_le_outside_literalRegion
      data hclean mu hregion hnonescape hepsilon)
    (pow_pos hepsilon _).le

/-! ## Explicit affine unit-tube producer -/

abbrev Plane := NSRSAmbient 2

theorem isOpen_affineExplicitPhysicalTube (r : ℝ) :
    IsOpen (affineExplicitPhysicalTube r) := by
  unfold affineExplicitPhysicalTube
  apply isOpen_iUnion
  intro q
  exact Metric.isOpen_ball

theorem measurableSet_affineExplicitPhysicalTube (r : ℝ) :
    MeasurableSet (affineExplicitPhysicalTube r) :=
  (isOpen_affineExplicitPhysicalTube r).measurableSet

/-- The literal affine zero fibre lies in the explicit unit tube. -/
theorem affineSheet_zeroFibre_subset_explicitPhysicalTube :
    affineSheetNSRSSkeleton.zeroFibre ⊆ affineExplicitPhysicalTube 1 := by
  intro z hz
  have hzstratum : z ∈ affineSheetPlaneStratum () := by
    rw [← affineSheetNSRSSkeleton_zeroFibre]
    exact hz
  let q : affineSheetPlaneStratum () := ⟨z, hzstratum⟩
  apply mem_affineExplicitPhysicalTube_of_dist_lt 1 q
  simp [q]

/-- The concrete affine residual capture is a literal-region nonescape
certificate at the explicit level `1 / sqrt 2`. -/
theorem affineSheet_hasLiteralUnitTubeNonescape :
    HasLiteralNearLevelNonescapeAt affineSheetNSRSSkeleton
      (affineExplicitPhysicalTube 1) (1 / Real.sqrt 2) := by
  constructor
  · positivity
  · exact affineSheet_explicitPhysicalTube_nonescape

/-- Model-specific pointwise suppression outside the explicit unit tube. -/
theorem affineSheet_residualGaussianLikelihood_le_outside_explicitUnitTube
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {x : Plane}
    (hx : x ∉ affineExplicitPhysicalTube 1) :
    residualGaussianLikelihood affineSheetNSRSSkeleton epsilon x ≤
      Real.exp (-((1 / Real.sqrt 2) ^ 2 /
        (2 * epsilon ^ 2))) := by
  exact residualGaussianLikelihood_le_outside_literalRegion
    affineSheetNSRSSkeleton affineSheet_hasLiteralUnitTubeNonescape hepsilon hx

/-- The affine unit-tube complement has a genuine probability-integral
Gaussian bound, without any canonical-source premise. -/
theorem setIntegral_affineSheet_explicitUnitTube_complement_le
    (mu : Measure Plane) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in (affineExplicitPhysicalTube 1)ᶜ,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon x ∂mu) ≤
      Real.exp (-((1 / Real.sqrt 2) ^ 2) / (2 * epsilon ^ 2)) := by
  exact setIntegral_residualGaussianLikelihood_le_outside_literalRegion
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    mu (measurableSet_affineExplicitPhysicalTube 1)
    affineSheet_hasLiteralUnitTubeNonescape hepsilon

/-- The same literal affine complement is negligible after every finite
normal scaling. -/
theorem rescaled_setIntegral_affineSheet_explicitUnitTube_complement_tendsto_zero
    (mu : Measure Plane) [IsProbabilityMeasure mu] (q : ℕ) :
    Tendsto
      (fun epsilon : ℝ =>
        (∫ x in (affineExplicitPhysicalTube 1)ᶜ,
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon x ∂mu) /
          epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact rescaled_setIntegral_literalRegion_complement_tendsto_zero
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    mu (measurableSet_affineExplicitPhysicalTube 1)
    affineSheet_hasLiteralUnitTubeNonescape q

end
end VPSP.G1_2LiteralPhysicalRegionNonescape20260924

#print axioms VPSP.G1_2LiteralPhysicalRegionNonescape20260924.residual_sq_lower_bound_outside_literalRegion
#print axioms VPSP.G1_2LiteralPhysicalRegionNonescape20260924.hasLiteralNearLevelNonescapeAt_canonicalPhysicalRegion
#print axioms VPSP.G1_2LiteralPhysicalRegionNonescape20260924.residualGaussianLikelihood_le_outside_literalRegion
#print axioms VPSP.G1_2LiteralPhysicalRegionNonescape20260924.setIntegral_residualGaussianLikelihood_le_outside_literalRegion
#print axioms VPSP.G1_2LiteralPhysicalRegionNonescape20260924.rescaled_setIntegral_literalRegion_complement_tendsto_zero
#print axioms VPSP.G1_2LiteralPhysicalRegionNonescape20260924.affineSheet_zeroFibre_subset_explicitPhysicalTube
#print axioms VPSP.G1_2LiteralPhysicalRegionNonescape20260924.affineSheet_hasLiteralUnitTubeNonescape
#print axioms VPSP.G1_2LiteralPhysicalRegionNonescape20260924.setIntegral_affineSheet_explicitUnitTube_complement_le
#print axioms VPSP.G1_2LiteralPhysicalRegionNonescape20260924.rescaled_setIntegral_affineSheet_explicitUnitTube_complement_tendsto_zero
