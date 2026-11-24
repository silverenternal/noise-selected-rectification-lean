import Research.NoiseSelectedRectification.N1AffineExplicitFibrewiseLocalMass20260924
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Integrable separable Gaussian envelope for the affine coupled density

The earlier finite-window estimate used a constant tangent factor.  That
factor is not integrable on the whole tangent axis.  Here the literal coupled
quadratic is bounded below by a positive quadratic in both variables, giving
an honest product of two integrable one-dimensional Gaussians.

The result proves finite mass on every measurable product cylinder, on every
fibrewise disjointified coordinate cell, on its exact physical pullback, and
on the whole coordinate plane.
-/

namespace VPSP.N1AffineIntegrableSeparableEnvelope20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.P2ProductSectionDomination

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The explicit positive separability coefficient. -/
def affineSeparableGaussianRate : ℝ := 1 / 4

theorem affineSeparableGaussianRate_pos : 0 < affineSeparableGaussianRate := by
  norm_num [affineSeparableGaussianRate]

/-- The same integrable Gaussian envelope is used in the normal and tangent
coordinates. -/
def affineSeparableGaussianEnvelope (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-affineSeparableGaussianRate * x ^ 2))

abbrev affineSeparableNormalEnvelope := affineSeparableGaussianEnvelope
abbrev affineSeparableTangentEnvelope := affineSeparableGaussianEnvelope

/-- Sum-of-squares coercivity of the exact coupled quadratic. -/
theorem quarter_normal_add_tangent_sq_le_coupled_quadratic (a t : ℝ) :
    affineSeparableGaussianRate * a ^ 2 +
      affineSeparableGaussianRate * t ^ 2 ≤
        (a + t) ^ 2 + t ^ 2 := by
  unfold affineSeparableGaussianRate
  nlinarith [sq_nonneg (3 * a + 4 * t), sq_nonneg t]

/-- The literal coupled density is bounded by a genuinely separable Gaussian
with positive decay in both coordinates. -/
theorem affineCoupledDensity_le_integrable_separableEnvelope (a t : ℝ) :
    affineCoupledDensity a t ≤
      affineSeparableNormalEnvelope a * affineSeparableTangentEnvelope t := by
  unfold affineCoupledDensity affineSeparableNormalEnvelope
    affineSeparableTangentEnvelope affineSeparableGaussianEnvelope
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hquad := quarter_normal_add_tangent_sq_le_coupled_quadratic a t
  linarith

theorem measurable_affineSeparableGaussianEnvelope :
    Measurable affineSeparableGaussianEnvelope := by
  unfold affineSeparableGaussianEnvelope
  fun_prop

/-- The normal factor has finite full-axis `lintegral`. -/
theorem lintegral_affineSeparableNormalEnvelope_lt_top :
    (∫⁻ a : ℝ, affineSeparableNormalEnvelope a ∂volume) < ∞ := by
  have hInt : Integrable (fun a : ℝ =>
      Real.exp (-affineSeparableGaussianRate * a ^ 2)) volume :=
    integrable_exp_neg_mul_sq affineSeparableGaussianRate_pos
  have hnonneg : 0 ≤ᵐ[volume] fun a : ℝ =>
      Real.exp (-affineSeparableGaussianRate * a ^ 2) :=
    Filter.Eventually.of_forall fun a => (Real.exp_pos _).le
  exact (hasFiniteIntegral_iff_ofReal hnonneg).mp hInt.hasFiniteIntegral

theorem lintegral_affineSeparableNormalEnvelope_ne_top :
    (∫⁻ a : ℝ, affineSeparableNormalEnvelope a ∂volume) ≠ ∞ :=
  lintegral_affineSeparableNormalEnvelope_lt_top.ne

/-- The tangent factor has the same finite full-axis `lintegral`. -/
theorem lintegral_affineSeparableTangentEnvelope_ne_top :
    (∫⁻ t : ℝ, affineSeparableTangentEnvelope t ∂volume) ≠ ∞ :=
  lintegral_affineSeparableNormalEnvelope_ne_top

theorem lintegral_affineSeparableTangentEnvelope_lt_top :
    (∫⁻ t : ℝ, affineSeparableTangentEnvelope t ∂volume) < ∞ :=
  lintegral_affineSeparableTangentEnvelope_ne_top.lt_top

/-- Quantitative product-envelope bound on every measurable normal/tangent
cylinder. -/
theorem lintegral_affineCoupledDensity_productCylinder_le_separableProduct
    (normalWindow tangentBase : Set ℝ)
    (hnormalWindow : MeasurableSet normalWindow)
    (htangentBase : MeasurableSet tangentBase) :
    (∫⁻ p in normalWindow ×ˢ tangentBase,
      affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume)) ≤
      (∫⁻ a in normalWindow, affineSeparableNormalEnvelope a ∂volume) *
        (∫⁻ t in tangentBase, affineSeparableTangentEnvelope t ∂volume) := by
  exact lintegral_sectionControlled_le_productEnvelope
    (normalWindow ×ˢ tangentBase) normalWindow tangentBase
    hnormalWindow htangentBase (by rfl)
    (Function.uncurry affineCoupledDensity)
    affineSeparableNormalEnvelope affineSeparableTangentEnvelope
    (fun p _hp => affineCoupledDensity_le_integrable_separableEnvelope p.1 p.2)
    measurable_affineSeparableGaussianEnvelope
    measurable_affineSeparableGaussianEnvelope

/-- Every measurable product cylinder, including one with the whole tangent
axis, has finite coupled mass. -/
theorem lintegral_affineCoupledDensity_productCylinder_lt_top
    (normalWindow tangentBase : Set ℝ)
    (hnormalWindow : MeasurableSet normalWindow)
    (htangentBase : MeasurableSet tangentBase) :
    (∫⁻ p in normalWindow ×ˢ tangentBase,
      affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume)) < ∞ := by
  have hnormal : (∫⁻ a in normalWindow,
      affineSeparableNormalEnvelope a ∂volume) < ∞ :=
    lt_of_le_of_lt (by
      have hle := lintegral_mono_set (μ := volume)
        (f := affineSeparableNormalEnvelope) (Set.subset_univ normalWindow)
      simpa only [setLIntegral_univ] using hle)
      lintegral_affineSeparableNormalEnvelope_lt_top
  have htangent : (∫⁻ t in tangentBase,
      affineSeparableTangentEnvelope t ∂volume) < ∞ :=
    lt_of_le_of_lt (by
      have hle := lintegral_mono_set (μ := volume)
        (f := affineSeparableTangentEnvelope) (Set.subset_univ tangentBase)
      simpa only [setLIntegral_univ] using hle)
      lintegral_affineSeparableTangentEnvelope_lt_top
  exact lt_of_le_of_lt
    (lintegral_affineCoupledDensity_productCylinder_le_separableProduct
      normalWindow tangentBase hnormalWindow htangentBase)
    (ENNReal.mul_lt_top hnormal htangent)

/-- The whole coupled coordinate plane has finite mass. -/
theorem lintegral_affineCoupledDensity_fullPlane_lt_top :
    (∫⁻ p : ℝ × ℝ, affineCoupledDensity p.1 p.2 ∂
      ((volume : Measure ℝ).prod volume)) < ∞ := by
  simpa only [Set.univ_prod_univ, setLIntegral_univ] using
    (lintegral_affineCoupledDensity_productCylinder_lt_top
      (Set.univ : Set ℝ) (Set.univ : Set ℝ)
      MeasurableSet.univ MeasurableSet.univ)

/-- Every tangent-base-only disjointified coordinate owner has finite mass,
even when the candidate tangent cover is unbounded. -/
theorem lintegral_fibrewiseDisjointified_affineCoupledDensity_lt_top
    (normalWindow : Set ℝ) (hnormalWindow : MeasurableSet normalWindow)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n)) (n : ℕ) :
    (∫⁻ p in fibrewiseDisjointifiedCoordinateCell normalWindow base n,
      affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume)) < ∞ := by
  exact lintegral_affineCoupledDensity_productCylinder_lt_top
    normalWindow (disjointifyCover base n) hnormalWindow
      (measurableSet_disjointifyCover base hbase n)

/-- Exact COV transports the stronger integrability result to every literal
pair-owned physical cell with its same translated physical weight. -/
theorem lintegral_affineExplicitFibrewisePhysicalWeight_lt_top
    (q : affineSheetPlaneStratum ())
    (normalWindow : Set ℝ) (hnormalWindow : MeasurableSet normalWindow)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n)) (n : ℕ) :
    (∫⁻ z in affineExplicitFibrewisePhysicalCell q normalWindow base n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) < ∞ := by
  rw [lintegral_affineExplicitFibrewisePhysicalWeight_eq_coordinate
    q hnormalWindow base hbase n]
  exact lintegral_fibrewiseDisjointified_affineCoupledDensity_lt_top
    normalWindow hnormalWindow base hbase n

end
end VPSP.N1AffineIntegrableSeparableEnvelope20260924

#print axioms VPSP.N1AffineIntegrableSeparableEnvelope20260924.quarter_normal_add_tangent_sq_le_coupled_quadratic
#print axioms VPSP.N1AffineIntegrableSeparableEnvelope20260924.affineCoupledDensity_le_integrable_separableEnvelope
#print axioms VPSP.N1AffineIntegrableSeparableEnvelope20260924.lintegral_affineSeparableNormalEnvelope_lt_top
#print axioms VPSP.N1AffineIntegrableSeparableEnvelope20260924.lintegral_affineSeparableTangentEnvelope_lt_top
#print axioms VPSP.N1AffineIntegrableSeparableEnvelope20260924.lintegral_affineCoupledDensity_fullPlane_lt_top
#print axioms VPSP.N1AffineIntegrableSeparableEnvelope20260924.lintegral_affineExplicitFibrewisePhysicalWeight_lt_top
