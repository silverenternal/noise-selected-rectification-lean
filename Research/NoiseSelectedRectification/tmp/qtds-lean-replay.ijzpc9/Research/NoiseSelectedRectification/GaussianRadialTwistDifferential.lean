import Research.NoiseSelectedRectification.GaussianRadialTwist
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Differential of a nonlinear Gaussian radial twist

This file closes the chain-rule boundary behind the candidate Jacobian in
`GaussianRadialTwist`.  It deliberately stops before claiming preservation of
Gaussian measure: that conclusion still needs a global change-of-variables
argument for the weighted measure.
-/

namespace VPSP.GaussianRadialTwistDifferential

open VPSP.GaussianRadialTwist
open MeasureTheory Set
open scoped ENNReal

noncomputable section

def affineProfile (κ r : ℝ) : ℝ := κ * (r - 4)

def affineRadialTwist (κ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  radialTwist (affineProfile κ)

def affineRadialTwistDerivative (κ : ℝ) (z : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let θ := affineProfile κ (radiusSquared z)
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.cos θ - 2 * κ * z.1 * (Real.sin θ * z.1 + Real.cos θ * z.2),
       -Real.sin θ - 2 * κ * z.2 * (Real.sin θ * z.1 + Real.cos θ * z.2);
       Real.sin θ + 2 * κ * z.1 * (Real.cos θ * z.1 - Real.sin θ * z.2),
       Real.cos θ + 2 * κ * z.2 * (Real.cos θ * z.1 - Real.sin θ * z.2)]).toContinuousLinearMap

theorem hasFDerivAt_affineRadialTwist (κ : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (affineRadialTwist κ) (affineRadialTwistDerivative κ z) z := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hθ :=
    (((hfst.pow 2).add (hsnd.pow 2)).sub_const 4).const_mul κ
  have hcos := (Real.hasDerivAt_cos
    (κ * (z.1 ^ 2 + z.2 ^ 2 - 4))).comp_hasFDerivAt z hθ
  have hsin := (Real.hasDerivAt_sin
    (κ * (z.1 ^ 2 + z.2 ^ 2 - 4))).comp_hasFDerivAt z hθ
  have hfirst := (hcos.mul hfst).sub (hsin.mul hsnd)
  have hsecond := (hsin.mul hfst).add (hcos.mul hsnd)
  unfold affineRadialTwist affineRadialTwistDerivative affineProfile radialTwist
    rotate radiusSquared
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfirst hsecond using 1 <;> try rfl
  ext <;> simp <;> ring

theorem affineRadialTwistDerivative_det (κ : ℝ) (z : ℝ × ℝ) :
    (affineRadialTwistDerivative κ z).det = 1 := by
  unfold affineRadialTwistDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  exact radialTwist_candidateJacobian_det_one
    (affineProfile κ (radiusSquared z)) κ z.1 z.2

theorem affineRadialTwist_bijective (κ : ℝ) :
    Function.Bijective (affineRadialTwist κ) :=
  radialTwist_bijective _

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The nonlinear affine-profile radial twist preserves planar Lebesgue
measure.  This is a genuine global change-of-variables conclusion, not an
inference from radius preservation alone. -/
theorem affineRadialTwist_map_volume (κ : ℝ) :
    Measure.map (affineRadialTwist κ) volume = volume := by
  have hchange := map_withDensity_abs_det_fderiv_eq_addHaar
    (μ := volume) (s := (Set.univ : Set (ℝ × ℝ)))
    MeasurableSet.univ.nullMeasurableSet
    (fun z _ => (hasFDerivAt_affineRadialTwist κ z).hasFDerivWithinAt)
    (affineRadialTwist_bijective κ).injective.injOn
  have himage : affineRadialTwist κ '' (Set.univ : Set (ℝ × ℝ)) = Set.univ :=
    Set.image_univ_of_surjective (affineRadialTwist_bijective κ).surjective
  rw [himage] at hchange
  simpa [affineRadialTwistDerivative_det] using hchange

/-- A measure-preserving map remains measure preserving after weighting by a
measurable invariant density. -/
theorem MeasurePreserving.withDensity_of_invariant
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : MeasurePreserving f μ μ) {ρ : α → ℝ≥0∞}
    (hρ : Measurable ρ) (hinvariant : ∀ x, ρ x = ρ (f x)) :
    MeasurePreserving f (μ.withDensity ρ) (μ.withDensity ρ) := by
  refine ⟨hf.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf.measurable hs,
    withDensity_apply ρ (hf.measurable hs),
    withDensity_apply ρ hs]
  calc
    (∫⁻ x in f ⁻¹' s, ρ x ∂μ) = ∫⁻ x in f ⁻¹' s, ρ (f x) ∂μ := by
      apply setLIntegral_congr_fun (hf.measurable hs)
      intro x _
      exact hinvariant x
    _ = ∫⁻ x in s, ρ x ∂μ :=
      hf.setLIntegral_comp_preimage hs hρ

def radialGaussianDensity (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(radiusSquared z) / 2))

def radialGaussianMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity radialGaussianDensity

/-- The normalized standard planar Gaussian density.  Its total-mass
normalization is not needed for the preservation proof, but naming it avoids
conflating the unnormalized radial weight with the probability law. -/
def standardGaussianDensity (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Real.pi)⁻¹) * Real.exp (-(radiusSquared z) / 2))

def standardGaussianMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity standardGaussianDensity

theorem radialGaussianDensity_measurable : Measurable radialGaussianDensity := by
  unfold radialGaussianDensity radiusSquared
  fun_prop

theorem standardGaussianDensity_measurable : Measurable standardGaussianDensity := by
  unfold standardGaussianDensity radiusSquared
  fun_prop

theorem radialGaussianDensity_affineRadialTwist (κ : ℝ) (z : ℝ × ℝ) :
    radialGaussianDensity z = radialGaussianDensity (affineRadialTwist κ z) := by
  unfold radialGaussianDensity affineRadialTwist
  rw [radiusSquared_radialTwist]

theorem standardGaussianDensity_affineRadialTwist (κ : ℝ) (z : ℝ × ℝ) :
    standardGaussianDensity z = standardGaussianDensity (affineRadialTwist κ z) := by
  unfold standardGaussianDensity affineRadialTwist
  rw [radiusSquared_radialTwist]

/-- The nonlinear radial-twist family preserves the planar radial Gaussian
measure.  This supplies an explicit inhabited nonlinear classical fibre core
without invoking a regular-Lagrangian-flow existence theorem. -/
theorem affineRadialTwist_measurePreserving_radialGaussian (κ : ℝ) :
    MeasurePreserving (affineRadialTwist κ)
      radialGaussianMeasure radialGaussianMeasure := by
  have hcontinuous : Continuous (affineRadialTwist κ) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hasFDerivAt_affineRadialTwist κ z).continuousAt
  exact MeasurePreserving.withDensity_of_invariant
    ⟨hcontinuous.measurable, affineRadialTwist_map_volume κ⟩
    radialGaussianDensity_measurable
    (radialGaussianDensity_affineRadialTwist κ)

/-- Exact preservation of the normalized standard planar Gaussian density. -/
theorem affineRadialTwist_measurePreserving_standardGaussian (κ : ℝ) :
    MeasurePreserving (affineRadialTwist κ)
      standardGaussianMeasure standardGaussianMeasure := by
  have hcontinuous : Continuous (affineRadialTwist κ) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hasFDerivAt_affineRadialTwist κ z).continuousAt
  exact MeasurePreserving.withDensity_of_invariant
    ⟨hcontinuous.measurable, affineRadialTwist_map_volume κ⟩
    standardGaussianDensity_measurable
    (standardGaussianDensity_affineRadialTwist κ)

end

end VPSP.GaussianRadialTwistDifferential

#print axioms VPSP.GaussianRadialTwistDifferential.hasFDerivAt_affineRadialTwist
#print axioms VPSP.GaussianRadialTwistDifferential.affineRadialTwistDerivative_det
#print axioms VPSP.GaussianRadialTwistDifferential.affineRadialTwist_map_volume
#print axioms VPSP.GaussianRadialTwistDifferential.affineRadialTwist_measurePreserving_radialGaussian
#print axioms VPSP.GaussianRadialTwistDifferential.affineRadialTwist_measurePreserving_standardGaussian
