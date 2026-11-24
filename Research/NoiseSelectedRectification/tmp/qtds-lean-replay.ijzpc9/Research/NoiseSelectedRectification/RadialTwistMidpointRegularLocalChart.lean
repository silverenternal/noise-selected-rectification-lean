import Research.NoiseSelectedRectification.RadialTwistMidpointPositiveNoiseRootTannery
import Research.NoiseSelectedRectification.TranslatedDilatedIntegral
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Genuine local source charts at regular midpoint roots

The complete midpoint fibre was previously equipped only with an eventual
inverse.  Here the inverse-function theorem is retained as an open partial
homeomorphism.  Its open target and the continuity of the actual Jacobian
produce a positive closed target box on which the determinant stays nonzero.
The corresponding source is compact, the zero-refresh midpoint map is
injective there, and Mathlib's Jacobian theorem gives an exact change of
variables for the **actual positive-refresh source integral**.

No chart radius or change-of-variables identity is assumed: both are derived
from regularity of the selected fibre point.
-/

namespace VPSP.RadialTwistMidpointRegularLocalChart

open Filter Set Topology MeasureTheory Metric
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreOverlap
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistMidpointInfiniteRadialFibers
open VPSP.RadialTwistMidpointPositiveNoiseRootTannery
open VPSP.TranslatedDilatedGaussianMass

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The invertible derivative at one point of the complete regular fibre. -/
def midpointRegularDerivativeEquiv (x : midpointPiFiber) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  let D : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x.1
  have hunit : IsUnit D.toLinearMap.det :=
    isUnit_iff_ne_zero.mpr (midpointPiFiber_det_ne_zero x.2)
  exact (LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv

theorem midpointRegularDerivativeEquiv_coe (x : midpointPiFiber) :
    (midpointRegularDerivativeEquiv x : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) =
      straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x.1 := by
  apply ContinuousLinearMap.ext
  intro y
  exact LinearMap.equivOfIsUnitDet_apply
    (isUnit_iff_ne_zero.mpr (midpointPiFiber_det_ne_zero x.2)) y

/-- The full open inverse chart furnished by the inverse-function theorem. -/
def midpointRegularLocalHomeomorph (x : midpointPiFiber) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  let hstrict : HasStrictFDerivAt
      (straightInterpolation Real.pi (1 / 2 : ℝ))
      (midpointRegularDerivativeEquiv x : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) x.1 := by
    rw [midpointRegularDerivativeEquiv_coe]
    exact hasStrictFDerivAt_straightInterpolation _ _ _
  hstrict.toOpenPartialHomeomorph
    (straightInterpolation Real.pi (1 / 2 : ℝ))

theorem midpointRegularLocalHomeomorph_coe (x : midpointPiFiber) :
    (midpointRegularLocalHomeomorph x : (ℝ × ℝ) → ℝ × ℝ) =
      straightInterpolation Real.pi (1 / 2 : ℝ) := by
  unfold midpointRegularLocalHomeomorph
  exact HasStrictFDerivAt.toOpenPartialHomeomorph_coe _

theorem midpointRegularLocalHomeomorph_root_mem_source (x : midpointPiFiber) :
    x.1 ∈ (midpointRegularLocalHomeomorph x).source := by
  unfold midpointRegularLocalHomeomorph
  exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

theorem midpointRegularLocalHomeomorph_target_mem (x : midpointPiFiber) :
    ((1, 0) : ℝ × ℝ) ∈ (midpointRegularLocalHomeomorph x).target := by
  have hmap := (midpointRegularLocalHomeomorph x).map_source
    (midpointRegularLocalHomeomorph_root_mem_source x)
  rw [midpointRegularLocalHomeomorph_coe, x.2] at hmap
  exact hmap

private theorem continuous_midpointJacobianDet :
    Continuous (fun z : ℝ × ℝ =>
      (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det) := by
  rw [show (fun z : ℝ × ℝ =>
      (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det) =
      fun z => 1 + (1 / 2 : ℝ) * (1 - 1 / 2) *
        (affineJacobianTrace Real.pi z - 2) by
    funext z
    exact straightInterpolationDerivative_det _ _ _]
  unfold affineJacobianTrace affineProfile radiusSquared
  fun_prop

/-- There is a positive closed target box around `(1,0)` which lies inside
the IFT target and on whose inverse image the actual midpoint determinant is
nonzero.  This is the derived chart-radius theorem. -/
theorem exists_midpointRegularTargetBox (x : midpointPiFiber) :
    ∃ δ > 0,
      localBox ((1, 0) : ℝ × ℝ) δ 1 ⊆
        (midpointRegularLocalHomeomorph x).target ∧
      ∀ y ∈ localBox ((1, 0) : ℝ × ℝ) δ 1,
        (straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
          ((midpointRegularLocalHomeomorph x).symm y)).det ≠ 0 := by
  let e := midpointRegularLocalHomeomorph x
  let J : ℝ × ℝ → ℝ := fun z =>
    (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det
  have hroot : e.symm ((1, 0) : ℝ × ℝ) = x.1 := by
    have hleft := e.left_inv (midpointRegularLocalHomeomorph_root_mem_source x)
    rw [midpointRegularLocalHomeomorph_coe, x.2] at hleft
    exact hleft
  have hJx : J x.1 ≠ 0 := midpointPiFiber_det_ne_zero x.2
  have hcontInv : ContinuousAt e.symm ((1, 0) : ℝ × ℝ) :=
    e.continuousAt_symm (midpointRegularLocalHomeomorph_target_mem x)
  have hcontJ : ContinuousAt (fun y => J (e.symm y)) ((1, 0) : ℝ × ℝ) :=
    continuous_midpointJacobianDet.continuousAt.comp hcontInv
  have hJevent : ∀ᶠ y in 𝓝 ((1, 0) : ℝ × ℝ), J (e.symm y) ≠ 0 := by
    have hopen : IsOpen ({0} : Set ℝ)ᶜ := isClosed_singleton.isOpen_compl
    have hmem : J (e.symm ((1, 0) : ℝ × ℝ)) ∈ ({0} : Set ℝ)ᶜ := by
      simpa [hroot] using hJx
    exact hcontJ (hopen.mem_nhds hmem)
  have htarget : ∀ᶠ y in 𝓝 ((1, 0) : ℝ × ℝ), y ∈ e.target :=
    e.open_target.mem_nhds (midpointRegularLocalHomeomorph_target_mem x)
  have hboth : ∀ᶠ y in 𝓝 ((1, 0) : ℝ × ℝ),
      y ∈ e.target ∧ J (e.symm y) ≠ 0 := htarget.and hJevent
  rw [Metric.eventually_nhds_iff] at hboth
  rcases hboth with ⟨r, hr, hrball⟩
  refine ⟨r / 2, by positivity, ?_, ?_⟩
  · intro y hy
    exact (hrball (by
      have hyNorm : ‖y - ((1, 0) : ℝ × ℝ)‖ ≤ r / 2 := by
        rcases (mem_localBox_iff.mp hy) with ⟨h1l, h1u, h2l, h2u⟩
        simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff,
          Prod.fst_sub, Prod.snd_sub]
        constructor <;> rw [abs_le] <;> constructor <;> norm_num at * <;> linarith
      rw [dist_eq_norm]
      exact hyNorm.trans_lt (half_lt_self hr))).1
  · intro y hy
    exact (hrball (by
      have hyNorm : ‖y - ((1, 0) : ℝ × ℝ)‖ ≤ r / 2 := by
        rcases (mem_localBox_iff.mp hy) with ⟨h1l, h1u, h2l, h2u⟩
        simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff,
          Prod.fst_sub, Prod.snd_sub]
        constructor <;> rw [abs_le] <;> constructor <;> norm_num at * <;> linarith
      rw [dist_eq_norm]
      exact hyNorm.trans_lt (half_lt_self hr))).2

/-- Canonical proof-selected target half-width. -/
def midpointRegularTargetRadius (x : midpointPiFiber) : ℝ :=
  Classical.choose (exists_midpointRegularTargetBox x)

theorem midpointRegularTargetRadius_pos (x : midpointPiFiber) :
    0 < midpointRegularTargetRadius x :=
  (Classical.choose_spec (exists_midpointRegularTargetBox x)).1

theorem midpointRegularTargetBox_subset (x : midpointPiFiber) :
    localBox ((1, 0) : ℝ × ℝ) (midpointRegularTargetRadius x) 1 ⊆
      (midpointRegularLocalHomeomorph x).target :=
  (Classical.choose_spec (exists_midpointRegularTargetBox x)).2.1

theorem midpointRegularTargetBox_det_ne_zero (x : midpointPiFiber)
    {y : ℝ × ℝ}
    (hy : y ∈ localBox ((1, 0) : ℝ × ℝ)
      (midpointRegularTargetRadius x) 1) :
    (straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
      ((midpointRegularLocalHomeomorph x).symm y)).det ≠ 0 :=
  (Classical.choose_spec (exists_midpointRegularTargetBox x)).2.2 y hy

/-- Compact source obtained by pulling the derived target box back through
the genuine IFT inverse. -/
def midpointRegularChartSource (x : midpointPiFiber) : Set (ℝ × ℝ) :=
  (midpointRegularLocalHomeomorph x).symm ''
    localBox ((1, 0) : ℝ × ℝ) (midpointRegularTargetRadius x) 1

theorem isCompact_midpointRegularChartSource (x : midpointPiFiber) :
    IsCompact (midpointRegularChartSource x) := by
  apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
  exact (midpointRegularLocalHomeomorph x).continuousOn_symm.mono
    (midpointRegularTargetBox_subset x)

theorem midpointRegularChartSource_subset_source (x : midpointPiFiber) :
    midpointRegularChartSource x ⊆ (midpointRegularLocalHomeomorph x).source := by
  rintro z ⟨y, hy, rfl⟩
  exact (midpointRegularLocalHomeomorph x).map_target
    (midpointRegularTargetBox_subset x hy)

theorem straightInterpolation_image_midpointRegularChartSource
    (x : midpointPiFiber) :
    straightInterpolation Real.pi (1 / 2 : ℝ) '' midpointRegularChartSource x =
      localBox ((1, 0) : ℝ × ℝ) (midpointRegularTargetRadius x) 1 := by
  ext y
  constructor
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    have hright := (midpointRegularLocalHomeomorph x).right_inv
      (midpointRegularTargetBox_subset x hw)
    rw [midpointRegularLocalHomeomorph_coe] at hright
    rw [hright]
    exact hw
  · intro hy
    refine ⟨(midpointRegularLocalHomeomorph x).symm y, ⟨y, hy, rfl⟩, ?_⟩
    simpa [midpointRegularLocalHomeomorph_coe] using
      (midpointRegularLocalHomeomorph x).right_inv
        (midpointRegularTargetBox_subset x hy)

theorem straightInterpolation_injOn_midpointRegularChartSource
    (x : midpointPiFiber) :
    Set.InjOn (straightInterpolation Real.pi (1 / 2 : ℝ))
      (midpointRegularChartSource x) := by
  intro a ha b hb hab
  apply (midpointRegularLocalHomeomorph x).injOn
    (midpointRegularChartSource_subset_source x ha)
    (midpointRegularChartSource_subset_source x hb)
  simpa [midpointRegularLocalHomeomorph_coe] using hab

/-- Real density divided by the genuine inverse-chart Jacobian. -/
def midpointRegularChartAmplitude (x : midpointPiFiber) (y : ℝ × ℝ) : ℝ :=
  (standardGaussianDensity ((midpointRegularLocalHomeomorph x).symm y)).toReal /
    |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
      ((midpointRegularLocalHomeomorph x).symm y)).det|

/-- The actual positive-refresh likelihood integrated over one derived
regular source chart. -/
def midpointRegularLocalSourceIntegral (c : ℝ) (x : midpointPiFiber) : ℝ :=
  ∫ z in midpointRegularChartSource x,
    additiveGaussianKernelReal (ouPosteriorVariance c (1 / 2 : ℝ))
        (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z) (1, 0) *
      (standardGaussianDensity z).toReal ∂volume

/-- Exact CoV identity for the actual positive-refresh local source
integral.  The chart radius and the Jacobian cancellation are conclusions of
the construction above, not theorem parameters. -/
theorem midpointRegularLocalSourceIntegral_cov
    (c : ℝ) (x : midpointPiFiber) :
    midpointRegularLocalSourceIntegral c x =
      ∫ y in localBox ((1, 0) : ℝ × ℝ)
          (midpointRegularTargetRadius x) 1,
        additiveGaussianKernelReal (ouPosteriorVariance c (1 / 2 : ℝ))
            (ouContractedInterpolation Real.pi c (1 / 2 : ℝ)
              ((midpointRegularLocalHomeomorph x).symm y)) (1, 0) *
          midpointRegularChartAmplitude x y ∂volume := by
  let S := midpointRegularChartSource x
  let F : ℝ × ℝ → ℝ × ℝ :=
    straightInterpolation Real.pi (1 / 2 : ℝ)
  let D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
    straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
  let g : ℝ × ℝ → ℝ := fun y =>
    additiveGaussianKernelReal (ouPosteriorVariance c (1 / 2 : ℝ))
        (ouContractedInterpolation Real.pi c (1 / 2 : ℝ)
          ((midpointRegularLocalHomeomorph x).symm y)) (1, 0) *
      midpointRegularChartAmplitude x y
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    (isCompact_midpointRegularChartSource x).measurableSet
    (fun z _ => (hasFDerivAt_straightInterpolation Real.pi (1 / 2 : ℝ) z).hasFDerivWithinAt)
    (straightInterpolation_injOn_midpointRegularChartSource x) g
  rw [straightInterpolation_image_midpointRegularChartSource] at hcov
  unfold midpointRegularLocalSourceIntegral
  change (∫ z in midpointRegularChartSource x,
      additiveGaussianKernelReal (ouPosteriorVariance c (1 / 2 : ℝ))
          (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z) (1, 0) *
        (standardGaussianDensity z).toReal ∂volume) = _
  rw [hcov]
  dsimp only [g, F, D]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem
    (isCompact_midpointRegularChartSource x).measurableSet] with z hz
  have hzSource := midpointRegularChartSource_subset_source x hz
  have hinv : (midpointRegularLocalHomeomorph x).symm
      (straightInterpolation Real.pi (1 / 2 : ℝ) z) = z := by
    simpa [midpointRegularLocalHomeomorph_coe] using
      (midpointRegularLocalHomeomorph x).left_inv hzSource
  have hyBox : straightInterpolation Real.pi (1 / 2 : ℝ) z ∈
      localBox ((1, 0) : ℝ × ℝ) (midpointRegularTargetRadius x) 1 := by
    rw [← straightInterpolation_image_midpointRegularChartSource]
    exact ⟨z, hz, rfl⟩
  have hdet : (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det ≠ 0 := by
    have h := midpointRegularTargetBox_det_ne_zero x hyBox
    rw [hinv] at h
    exact h
  simp only [smul_eq_mul, midpointRegularChartAmplitude, hinv]
  field_simp [abs_ne_zero.mpr hdet]

end

end VPSP.RadialTwistMidpointRegularLocalChart

#print axioms VPSP.RadialTwistMidpointRegularLocalChart.exists_midpointRegularTargetBox
#print axioms VPSP.RadialTwistMidpointRegularLocalChart.midpointRegularLocalSourceIntegral_cov
