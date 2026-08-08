import Research.NoiseSelectedRectification.P1RadialFixedAtlasLikelihoodEnvelope

/-!
# Actual source--chart distortion on the radial fixed atlas

The countable-atlas target requires a *geometric* distortion field, not an
arbitrary summable envelope.  For the radial caustic witness the normal chart
is `(φ,h) ↦ (r+h)(cos φ, sin φ)`.  Its absolute Jacobian is `|r+h|`, while the
standard Gaussian prior is `(2π)⁻¹ exp (-(r+h)^2/2)`.  Their product is the
already-defined `sourceGaussianTubeFactor`.

This file defines the actual effective-tube supremum of that ratio relative
to the central-circle source density and proves that it is bounded by an
explicit constant.  The bound is derived from the real prior and the real
coordinate Jacobian; it is not introduced as a branchwise envelope.

The physical and rescaled normal costs are intentionally kept separate:
`P1RadialFixedAtlasQuantitativeRemainder` proves respectively bounds for
`(L+1)/a` and `(L+1)/a^2`.  This module only discharges the independent
prior--chart distortion factor `D_n`.
-/

namespace VPSP.P1RadialFixedAtlasSourceDistortion

open Set
open VPSP.P1RadialFixedAtlasGeometry
open VPSP.P1RadialFixedAtlasQuantitativeRemainder
open VPSP.P1RadialFixedAtlasLikelihoodEnvelope
open VPSP.P1RadialIntrinsicGeometry
open VPSP.P1QuadraticNormalEnvelope
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistMidpointOneCircleGaussianScaling

noncomputable section

/-- The true source-density times polar-chart-Jacobian ratio, normalized at
the central caustic circle. -/
def positiveCausticFixedAtlasSourceChartRatio (n : ℕ) (h : ℝ) : ℝ :=
  sourceGaussianTubeFactor (positiveCausticRadius Real.pi n) h /
    sourceGaussianTubeFactor (positiveCausticRadius Real.pi n) 0

/-- The literal effective normal window used by the nonlinear likelihood
bound.  It includes both the fixed geometric radius and the physical
quadratic-remainder restriction. -/
def positiveCausticFixedAtlasEffectiveNormalWindow (n : ℕ) : Set ℝ :=
  Set.Icc (-positiveCausticFixedAtlasLikelihoodRadius n)
    (positiveCausticFixedAtlasLikelihoodRadius n)

/-- The actual radial chart distortion required in the `G_q` target: the
supremum of the normalized prior-times-Jacobian ratio over the *effective*
normal tube. -/
def positiveCausticFixedAtlasSourceChartDistortion (n : ℕ) : ℝ :=
  sSup (positiveCausticFixedAtlasSourceChartRatio n ''
    positiveCausticFixedAtlasEffectiveNormalWindow n)

/-- A radius-independent bound obtained from the literal fixed window:
`|h| ≤ 1/(8r)`. -/
def positiveCausticFixedAtlasSourceChartDistortionBound : ℝ :=
  17 * Real.exp (1 / 8 : ℝ) / 16

theorem positiveCausticFixedAtlasSourceChartCentral_pos (n : ℕ) :
    0 < sourceGaussianTubeFactor (positiveCausticRadius Real.pi n) 0 := by
  unfold sourceGaussianTubeFactor
  have hr : 0 < positiveCausticRadius Real.pi n :=
    positiveCausticRadius_pos Real.pi_pos n
  simp only [add_zero]
  rw [abs_of_pos hr]
  positivity

/-- On the actual effective window, the source prior and the true polar
Jacobian have the stated explicit ratio bound. -/
theorem positiveCausticFixedAtlasSourceChartRatio_le_bound
    (n : ℕ) {h : ℝ}
    (hh : h ∈ positiveCausticFixedAtlasEffectiveNormalWindow n) :
    positiveCausticFixedAtlasSourceChartRatio n h ≤
      positiveCausticFixedAtlasSourceChartDistortionBound := by
  have hwindow : |h| ≤ positiveCausticFixedAtlasLikelihoodRadius n := by
    exact abs_le.mpr hh
  have hfactor := sourceGaussianTubeFactor_le_on_positiveCaustic_fixedAtlas n hwindow
  have hcentral : 0 < sourceGaussianTubeFactor (positiveCausticRadius Real.pi n) 0 :=
    positiveCausticFixedAtlasSourceChartCentral_pos n
  unfold positiveCausticFixedAtlasSourceChartRatio
    positiveCausticFixedAtlasSourceChartDistortionBound
  apply (div_le_iff₀ hcentral).2
  calc
    sourceGaussianTubeFactor (positiveCausticRadius Real.pi n) h ≤
        (17 * Real.exp (1 / 8 : ℝ) / (32 * Real.pi)) *
          positiveCausticRadius Real.pi n *
            Real.exp (-(positiveCausticRadius Real.pi n ^ 2) / 2) := hfactor
    _ = (17 * Real.exp (1 / 8 : ℝ) / 16) *
        sourceGaussianTubeFactor (positiveCausticRadius Real.pi n) 0 := by
      unfold sourceGaussianTubeFactor
      have hr : 0 < positiveCausticRadius Real.pi n :=
        positiveCausticRadius_pos Real.pi_pos n
      simp only [add_zero]
      rw [abs_of_pos hr]
      field_simp [Real.pi_ne_zero]
      ring

theorem positiveCausticFixedAtlasSourceChartRatio_mem_image
    (n : ℕ) {h : ℝ}
    (hh : h ∈ positiveCausticFixedAtlasEffectiveNormalWindow n) :
    positiveCausticFixedAtlasSourceChartRatio n h ∈
      positiveCausticFixedAtlasSourceChartRatio n ''
        positiveCausticFixedAtlasEffectiveNormalWindow n :=
  ⟨h, hh, rfl⟩

theorem positiveCausticFixedAtlasSourceChartRatio_image_bddAbove (n : ℕ) :
    BddAbove (positiveCausticFixedAtlasSourceChartRatio n ''
      positiveCausticFixedAtlasEffectiveNormalWindow n) := by
  refine ⟨positiveCausticFixedAtlasSourceChartDistortionBound, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact positiveCausticFixedAtlasSourceChartRatio_le_bound n hh

/-- The actual supremum distortion is finite and uniformly bounded. -/
theorem positiveCausticFixedAtlasSourceChartDistortion_le_bound (n : ℕ) :
    positiveCausticFixedAtlasSourceChartDistortion n ≤
      positiveCausticFixedAtlasSourceChartDistortionBound := by
  unfold positiveCausticFixedAtlasSourceChartDistortion
  apply csSup_le
  · refine ⟨positiveCausticFixedAtlasSourceChartRatio n 0, ?_⟩
    apply positiveCausticFixedAtlasSourceChartRatio_mem_image
    unfold positiveCausticFixedAtlasEffectiveNormalWindow
    have hpos : 0 < positiveCausticFixedAtlasLikelihoodRadius n :=
      positiveCausticFixedAtlasLikelihoodRadius_pos n
    exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact positiveCausticFixedAtlasSourceChartRatio_le_bound n hh

/-- The supremum field genuinely dominates every point of the effective
tube; this is the direction needed when the `G_q` geometry controls the
nonlinear likelihood chart by chart. -/
theorem positiveCausticFixedAtlasSourceChartRatio_le_distortion
    (n : ℕ) {h : ℝ}
    (hh : h ∈ positiveCausticFixedAtlasEffectiveNormalWindow n) :
    positiveCausticFixedAtlasSourceChartRatio n h ≤
      positiveCausticFixedAtlasSourceChartDistortion n := by
  unfold positiveCausticFixedAtlasSourceChartDistortion
  apply le_csSup
  · exact positiveCausticFixedAtlasSourceChartRatio_image_bddAbove n
  · exact positiveCausticFixedAtlasSourceChartRatio_mem_image n hh

/-- The actual distortion field is positive: the central normal coordinate
belongs to every effective tube and has normalized ratio one. -/
theorem one_le_positiveCausticFixedAtlasSourceChartDistortion (n : ℕ) :
    1 ≤ positiveCausticFixedAtlasSourceChartDistortion n := by
  have hzero : (0 : ℝ) ∈ positiveCausticFixedAtlasEffectiveNormalWindow n := by
    unfold positiveCausticFixedAtlasEffectiveNormalWindow
    have hpos : 0 < positiveCausticFixedAtlasLikelihoodRadius n :=
      positiveCausticFixedAtlasLikelihoodRadius_pos n
    exact ⟨by linarith, by linarith⟩
  have hdom := positiveCausticFixedAtlasSourceChartRatio_le_distortion n hzero
  have hcentral : 0 < sourceGaussianTubeFactor (positiveCausticRadius Real.pi n) 0 :=
    positiveCausticFixedAtlasSourceChartCentral_pos n
  simpa [positiveCausticFixedAtlasSourceChartRatio, hcentral.ne'] using hdom

/-- A tiny summability transport lemma used below.  The key point is that the
multiplier is the verified `D_n`, whose bound was derived from the actual
source density and chart Jacobian, rather than a separately assumed sequence. -/
private theorem summable_sourceChartDistortion_mul
    {f : ℕ → ℝ} (hf : Summable f) (hf_nonneg : ∀ n, 0 ≤ f n) :
    Summable (fun n ↦ positiveCausticFixedAtlasSourceChartDistortion n * f n) := by
  have hscaled : Summable (fun n ↦
      positiveCausticFixedAtlasSourceChartDistortionBound * f n) :=
    hf.mul_left positiveCausticFixedAtlasSourceChartDistortionBound
  apply hscaled.of_nonneg_of_le
  · intro n
    exact mul_nonneg (le_trans zero_le_one
      (one_le_positiveCausticFixedAtlasSourceChartDistortion n)) (hf_nonneg n)
  · intro n
    exact mul_le_mul_of_nonneg_right
      (positiveCausticFixedAtlasSourceChartDistortion_le_bound n) (hf_nonneg n)

/-- A derived source--chart complexity budget for the strengthened `G_q`
integrand.  The first inverse-scale term is the fixed *physical* atlas
radius; `CoupledNormalWindowComplexity` is `(L+1)/a`, while
`RescaledRemainderComplexity` is the logically separate `(L+1)/a²` term
after anisotropic rescaling.  The factor `D_n` is the actual effective-tube
source--chart distortion defined above. -/
def positiveCausticFixedAtlasSourceChartComplexityBudget (q n : ℕ) : ℝ :=
  positiveCausticFixedAtlasSourceChartDistortion n *
    (positiveCausticRadius Real.pi n *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)) *
      (1 + (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q +
        ((positiveCausticFixedAtlasRemainderConstant n + 1) /
          positiveCausticNormalScale Real.pi n) ^ q +
        ((positiveCausticFixedAtlasRemainderConstant n + 1) /
          (positiveCausticNormalScale Real.pi n) ^ 2) ^ q)

/-- The radial noncompact family has a derived summable source--chart budget
with the actual `D_n` and both physical and rescaled quadratic-remainder
costs.  This closes the distortion part of the witness calculation.  It does
**not** identify this coordinate budget with P1's `pi/J dH` integral: that
requires the still-open nonlinear normal-bundle/coarea bridge. -/
theorem summable_positiveCausticFixedAtlasSourceChartComplexityBudget (q : ℕ) :
    Summable (positiveCausticFixedAtlasSourceChartComplexityBudget q) := by
  let base : ℕ → ℝ := fun n ↦ positiveCausticRadius Real.pi n *
    Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)
  let radius_cost : ℕ → ℝ := fun n ↦ positiveCausticRadius Real.pi n *
    (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)
  let physical_cost : ℕ → ℝ := fun n ↦
    positiveCausticFixedAtlasCoupledNormalWindowComplexity q n
  let rescaled_cost : ℕ → ℝ := fun n ↦
    positiveCausticFixedAtlasRescaledRemainderComplexity q n
  have hbase : Summable base := by
    apply (summable_positiveCausticFixedAtlasSourceRemainderComplexity 0).congr
    intro n
    simp [base, positiveCausticFixedAtlasSourceRemainderComplexity,
      positiveCausticFixedAtlasRemainderConstant]
  have hbase_nonneg : ∀ n, 0 ≤ base n := by
    intro n
    exact mul_nonneg (positiveCausticRadius_pos Real.pi_pos n).le (Real.exp_nonneg _)
  have hradius : Summable radius_cost := by
    have hbase_radius := summable_positiveCausticFixedAtlasRadiusComplexity (q + 1)
    have hscaled := hbase_radius.mul_left (1 / 8 : ℝ)
    apply hscaled.congr
    intro n
    let r := positiveCausticRadius Real.pi n
    let R := positiveCausticRadiusSq Real.pi n
    dsimp [positiveCausticFixedAtlasRadiusComplexity, radius_cost]
    rw [positiveCausticFixedAtlasNormalRadius_inv]
    change (1 / 8 : ℝ) * ((8 * r) ^ (q + 1) * Real.exp (-R / 2)) =
      r * (8 * r) ^ q * Real.exp (-R / 2)
    ring
  have hradius_nonneg : ∀ n, 0 ≤ radius_cost n := by
    intro n
    exact mul_nonneg
      (mul_nonneg (positiveCausticRadius_pos Real.pi_pos n).le
        (pow_nonneg (inv_nonneg.mpr
          (positiveCausticFixedAtlasNormalRadius_pos n).le) _))
      (Real.exp_nonneg _)
  have hphysical : Summable physical_cost := by
    simpa [physical_cost] using
      summable_positiveCausticFixedAtlasCoupledNormalWindowComplexity q
  have hphysical_nonneg : ∀ n, 0 ≤ physical_cost n := by
    intro n
    unfold physical_cost positiveCausticFixedAtlasCoupledNormalWindowComplexity
    have hratio_nonneg : 0 ≤
        (positiveCausticFixedAtlasRemainderConstant n + 1) /
          positiveCausticNormalScale Real.pi n := by
      apply div_nonneg
      · linarith [positiveCausticFixedAtlasRemainderConstant_nonneg n]
      · exact (positiveCausticNormalScale_pos Real.pi_pos n).le
    exact mul_nonneg
      (mul_nonneg (positiveCausticRadius_pos Real.pi_pos n).le
        (pow_nonneg hratio_nonneg _))
      (Real.exp_nonneg _)
  have hrescaled : Summable rescaled_cost := by
    simpa [rescaled_cost] using
      summable_positiveCausticFixedAtlasRescaledRemainderComplexity q
  have hrescaled_nonneg : ∀ n, 0 ≤ rescaled_cost n := by
    intro n
    unfold rescaled_cost positiveCausticFixedAtlasRescaledRemainderComplexity
    have hratio_nonneg : 0 ≤
        (positiveCausticFixedAtlasRemainderConstant n + 1) /
          (positiveCausticNormalScale Real.pi n) ^ 2 := by
      apply div_nonneg
      · linarith [positiveCausticFixedAtlasRemainderConstant_nonneg n]
      · positivity
    exact mul_nonneg
      (mul_nonneg (positiveCausticRadius_pos Real.pi_pos n).le
        (pow_nonneg hratio_nonneg _))
      (Real.exp_nonneg _)
  have hsum : Summable (fun n ↦
      positiveCausticFixedAtlasSourceChartDistortion n * base n +
        positiveCausticFixedAtlasSourceChartDistortion n * radius_cost n +
        positiveCausticFixedAtlasSourceChartDistortion n * physical_cost n +
        positiveCausticFixedAtlasSourceChartDistortion n * rescaled_cost n) :=
    by
      simpa only [add_assoc] using
        ((summable_sourceChartDistortion_mul hbase hbase_nonneg).add
          (summable_sourceChartDistortion_mul hradius hradius_nonneg)).add
            ((summable_sourceChartDistortion_mul hphysical hphysical_nonneg).add
              (summable_sourceChartDistortion_mul hrescaled hrescaled_nonneg))
  apply hsum.congr
  intro n
  simp only [base, radius_cost, physical_cost, rescaled_cost,
    positiveCausticFixedAtlasSourceChartComplexityBudget,
    positiveCausticFixedAtlasCoupledNormalWindowComplexity,
    positiveCausticFixedAtlasRescaledRemainderComplexity]
  ring

end

end VPSP.P1RadialFixedAtlasSourceDistortion

#print axioms VPSP.P1RadialFixedAtlasSourceDistortion.positiveCausticFixedAtlasSourceChartRatio_le_bound
#print axioms VPSP.P1RadialFixedAtlasSourceDistortion.positiveCausticFixedAtlasSourceChartDistortion_le_bound
#print axioms VPSP.P1RadialFixedAtlasSourceDistortion.positiveCausticFixedAtlasSourceChartRatio_le_distortion
#print axioms VPSP.P1RadialFixedAtlasSourceDistortion.one_le_positiveCausticFixedAtlasSourceChartDistortion
#print axioms VPSP.P1RadialFixedAtlasSourceDistortion.summable_positiveCausticFixedAtlasSourceChartComplexityBudget
