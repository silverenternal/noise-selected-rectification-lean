import Research.NoiseSelectedRectification.RadialTwistTerminalOutsideTightness

/-!
# Global terminal separation for the radial outside continuum

The compact-plus-tail argument is not sharp for the affine radial twist.
Because the target map preserves the genuine Euclidean radius exactly, a
strict radial core margin separates the terminal image of the base point from
the entire core complement, including arbitrarily remote source points.

This file works in an explicit Euclidean `Fin 2` realization instead of
silently using Mathlib's max norm on `Real x Real`.  Reverse triangle
inequalities give global lower/upper radial-amplitude bounds for the
OU-contracted centre.  Under one explicit positive endpoint-gap inequality,
the complete outside posterior denominator is therefore bounded directly by
the separated Gaussian kernel, with no fixed-cutoff kernel-height tail term.

The result is a denominator theorem only.  It does not control the weighted
vector numerator or identify the endpoint rectification velocity.
-/

namespace VPSP.RadialTwistGlobalTerminalSeparation

open Set MeasureTheory Filter Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedInjectivity
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.PosteriorSeparationGate

noncomputable section

/-- The pair plane embedded in its genuine Euclidean norm, rather than the
product max norm carried by `Real x Real`. -/
def toEuclidean (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x.1, x.2]

def euclideanRadius (x : ℝ × ℝ) : ℝ := ‖toEuclidean x‖

theorem toEuclidean_add (x y : ℝ × ℝ) :
    toEuclidean (x + y) = toEuclidean x + toEuclidean y := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [toEuclidean]

theorem toEuclidean_sub (x y : ℝ × ℝ) :
    toEuclidean (x - y) = toEuclidean x - toEuclidean y := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [toEuclidean]

theorem toEuclidean_smul (a : ℝ) (x : ℝ × ℝ) :
    toEuclidean (a • x) = a • toEuclidean x := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [toEuclidean]

theorem euclideanRadius_sq (x : ℝ × ℝ) :
    euclideanRadius x ^ 2 = radiusSquared x := by
  unfold euclideanRadius
  rw [EuclideanSpace.norm_sq_eq]
  simp [toEuclidean, Fin.sum_univ_two, radiusSquared]

theorem radiusSquared_sub_rev (x y : ℝ × ℝ) :
    radiusSquared (x - y) = radiusSquared (y - x) := by
  unfold radiusSquared
  change (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 =
    (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2
  ring

theorem euclideanRadius_nonneg (x : ℝ × ℝ) : 0 ≤ euclideanRadius x :=
  norm_nonneg _

theorem euclideanRadius_affineRadialTwist (κ : ℝ) (x : ℝ × ℝ) :
    euclideanRadius (affineRadialTwist κ x) = euclideanRadius x := by
  apply (sq_eq_sq₀ (euclideanRadius_nonneg _) (euclideanRadius_nonneg _)).mp
  rw [euclideanRadius_sq, euclideanRadius_sq]
  unfold affineRadialTwist
  exact radiusSquared_radialTwist _ _

theorem euclideanRadius_smul_of_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ × ℝ) :
    euclideanRadius (a • x) = a * euclideanRadius x := by
  unfold euclideanRadius
  rw [toEuclidean_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

/-- Lower radial-amplitude bound for the contracted centre. -/
theorem contractedCentre_euclideanRadius_lower
    {κ c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ × ℝ) :
    (t - (1 - t) * ouRetainedScale c) * euclideanRadius x ≤
      euclideanRadius (ouContractedInterpolation κ c t x) := by
  have hs := ouRetainedScale_mem_Icc hc0 hc1
  have hεs : 0 ≤ (1 - t) * ouRetainedScale c :=
    mul_nonneg (sub_nonneg.mpr ht1) hs.1
  have hG :
      toEuclidean (ouContractedInterpolation κ c t x) =
        ((1 - t) * ouRetainedScale c) • toEuclidean x +
          t • toEuclidean (affineRadialTwist κ x) := by
    unfold ouContractedInterpolation
    rw [toEuclidean_add, toEuclidean_smul, toEuclidean_smul,
      toEuclidean_smul]
    rw [smul_smul]
  have htriangle :
      ‖t • toEuclidean (affineRadialTwist κ x)‖ ≤
        ‖toEuclidean (ouContractedInterpolation κ c t x)‖ +
          ‖((1 - t) * ouRetainedScale c) • toEuclidean x‖ := by
    rw [hG]
    have h := norm_sub_le
      (((1 - t) * ouRetainedScale c) • toEuclidean x +
        t • toEuclidean (affineRadialTwist κ x))
      (((1 - t) * ouRetainedScale c) • toEuclidean x)
    simpa [add_sub_cancel_left] using h
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht0, abs_of_nonneg hεs,
    ← euclideanRadius, ← euclideanRadius,
    euclideanRadius_affineRadialTwist] at htriangle
  change t * euclideanRadius x ≤
    euclideanRadius (ouContractedInterpolation κ c t x) +
      (1 - t) * ouRetainedScale c * euclideanRadius x at htriangle
  linarith

/-- Matching upper radial-amplitude bound. -/
theorem contractedCentre_euclideanRadius_upper
    {κ c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ × ℝ) :
    euclideanRadius (ouContractedInterpolation κ c t x) ≤
      (t + (1 - t) * ouRetainedScale c) * euclideanRadius x := by
  have hs := ouRetainedScale_mem_Icc hc0 hc1
  have hεs : 0 ≤ (1 - t) * ouRetainedScale c :=
    mul_nonneg (sub_nonneg.mpr ht1) hs.1
  have hG :
      toEuclidean (ouContractedInterpolation κ c t x) =
        ((1 - t) * ouRetainedScale c) • toEuclidean x +
          t • toEuclidean (affineRadialTwist κ x) := by
    unfold ouContractedInterpolation
    rw [toEuclidean_add, toEuclidean_smul, toEuclidean_smul,
      toEuclidean_smul]
    rw [smul_smul]
  unfold euclideanRadius
  rw [hG]
  calc
    ‖((1 - t) * ouRetainedScale c) • toEuclidean x +
        t • toEuclidean (affineRadialTwist κ x)‖ ≤
      ‖((1 - t) * ouRetainedScale c) • toEuclidean x‖ +
        ‖t • toEuclidean (affineRadialTwist κ x)‖ := norm_add_le _ _
    _ = (t + (1 - t) * ouRetainedScale c) * ‖toEuclidean x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hεs, abs_of_nonneg ht0]
      rw [show ‖toEuclidean (affineRadialTwist κ x)‖ = ‖toEuclidean x‖ by
        exact euclideanRadius_affineRadialTwist κ x]
      ring

/-- Named global radial separation budget. -/
def globalContractedRadialGap (c t Q δ : ℝ) : ℝ :=
  (t - (1 - t) * ouRetainedScale c) * Real.sqrt Q -
    (t + (1 - t) * ouRetainedScale c) * Real.sqrt (Q - δ)

@[simp] theorem globalContractedRadialGap_one (c Q δ : ℝ) :
    globalContractedRadialGap c 1 Q δ =
      Real.sqrt Q - Real.sqrt (Q - δ) := by
  simp [globalContractedRadialGap]

theorem terminalRadialGap_pos {Q δ : ℝ}
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ) :
    0 < Real.sqrt Q - Real.sqrt (Q - δ) := by
  have hQ : 0 ≤ Q := by linarith
  exact sub_pos.mpr (Real.sqrt_lt_sqrt hQδ (by linarith))

/-- Both scalar conditions used by the global separation theorem hold on an
actual neighborhood of terminal time; they are not ad hoc pointwise
assumptions that might fail arbitrarily close to `t=1`. -/
theorem eventually_globalGap_and_radialCoefficient_pos
    (c : ℝ) {Q δ : ℝ} (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (1 : ℝ),
      0 < globalContractedRadialGap c t Q δ ∧
        0 < t - (1 - t) * ouRetainedScale c := by
  have hgapContinuous : ContinuousAt
      (fun t : ℝ => globalContractedRadialGap c t Q δ) 1 := by
    unfold globalContractedRadialGap
    fun_prop
  have hcoefContinuous : ContinuousAt
      (fun t : ℝ => t - (1 - t) * ouRetainedScale c) 1 := by
    fun_prop
  have hgapAt : 0 < globalContractedRadialGap c 1 Q δ := by
    simpa using terminalRadialGap_pos hQδ hδ
  have hgapEventual := hgapContinuous.eventually (Ioi_mem_nhds hgapAt)
  have hcoefAt : 0 < (1 : ℝ) - (1 - 1) * ouRetainedScale c := by norm_num
  have hcoefEventual := hcoefContinuous.eventually (Ioi_mem_nhds hcoefAt)
  exact hgapEventual.and hcoefEventual

theorem euclideanRadius_le_sqrt_of_radiusSquared_le
    {x : ℝ × ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hx : radiusSquared x ≤ B) :
    euclideanRadius x ≤ Real.sqrt B := by
  apply (sq_le_sq₀ (euclideanRadius_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [euclideanRadius_sq, Real.sq_sqrt hB]
  exact hx

theorem sqrt_le_euclideanRadius_of_le_radiusSquared
    {x : ℝ × ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hx : B ≤ radiusSquared x) :
    Real.sqrt B ≤ euclideanRadius x := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (euclideanRadius_nonneg _)).mp
  rw [Real.sq_sqrt hB, euclideanRadius_sq]
  exact hx

/-- Strict core interior gives a positive terminal separation from every
outside source point, with no compact cutoff. -/
theorem terminal_global_outside_separation
    {κ α δ : ℝ} {x0 x : ℝ × ℝ}
    (hQ : 0 ≤ coreThreshold κ α - δ)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hx : x ∈ (radialCore κ α)ᶜ) :
    (Real.sqrt (coreThreshold κ α) -
        Real.sqrt (coreThreshold κ α - δ)) ^ 2 ≤
      radiusSquared (affineRadialTwist κ x0 - affineRadialTwist κ x) := by
  have hQ0 : 0 ≤ coreThreshold κ α := by linarith
  have hxrad : coreThreshold κ α ≤ radiusSquared x := by
    change ¬ radiusSquared x ≤ coreThreshold κ α at hx
    exact le_of_lt (lt_of_not_ge hx)
  have hx0R := euclideanRadius_le_sqrt_of_radiusSquared_le hQ hmargin
  have hxR := sqrt_le_euclideanRadius_of_le_radiusSquared hQ0 hxrad
  have hreverse := norm_sub_norm_le
    (toEuclidean (affineRadialTwist κ x))
    (toEuclidean (affineRadialTwist κ x0))
  rw [← toEuclidean_sub] at hreverse
  change euclideanRadius (affineRadialTwist κ x) -
    euclideanRadius (affineRadialTwist κ x0) ≤
      euclideanRadius (affineRadialTwist κ x - affineRadialTwist κ x0) at hreverse
  rw [euclideanRadius_affineRadialTwist,
    euclideanRadius_affineRadialTwist] at hreverse
  have hgap0 : 0 ≤ Real.sqrt (coreThreshold κ α) -
      Real.sqrt (coreThreshold κ α - δ) := by
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hnorm : Real.sqrt (coreThreshold κ α) -
      Real.sqrt (coreThreshold κ α - δ) ≤
        euclideanRadius (affineRadialTwist κ x - affineRadialTwist κ x0) := by
    linarith
  have hsquare := (sq_le_sq₀ hgap0 (euclideanRadius_nonneg _)).2 hnorm
  rw [euclideanRadius_sq] at hsquare
  rw [radiusSquared_sub_rev] at hsquare
  exact hsquare

/-- Near `t=1`, the radial amplitude gap separates the entire outside
continuum uniformly. -/
theorem contracted_global_outside_separation
    {κ α c t Q δ : ℝ} {x0 x : ℝ × ℝ}
    (hQdef : Q = coreThreshold κ α)
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcoef : 0 ≤ t - (1 - t) * ouRetainedScale c)
    (hmargin : radiusSquared x0 ≤ Q - δ)
    (hx : x ∈ (radialCore κ α)ᶜ) :
    globalContractedRadialGap c t Q δ ≤
      euclideanRadius
        (ouContractedInterpolation κ c t x -
          ouContractedInterpolation κ c t x0) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hxrad : Q ≤ radiusSquared x := by
    subst Q
    change ¬ radiusSquared x ≤ coreThreshold κ α at hx
    exact le_of_lt (lt_of_not_ge hx)
  have hx0R := euclideanRadius_le_sqrt_of_radiusSquared_le hQδ hmargin
  have hxR := sqrt_le_euclideanRadius_of_le_radiusSquared hQ0 hxrad
  have hlower := contractedCentre_euclideanRadius_lower (κ := κ)
    hc0 hc1 ht0 ht1 x
  have hupper := contractedCentre_euclideanRadius_upper (κ := κ)
    hc0 hc1 ht0 ht1 x0
  have hplus0 : 0 ≤ t + (1 - t) * ouRetainedScale c := by
    have hs := ouRetainedScale_mem_Icc hc0 hc1
    exact add_nonneg ht0 (mul_nonneg (sub_nonneg.mpr ht1) hs.1)
  have hreverse := norm_sub_norm_le
    (toEuclidean (ouContractedInterpolation κ c t x))
    (toEuclidean (ouContractedInterpolation κ c t x0))
  rw [← toEuclidean_sub] at hreverse
  change euclideanRadius (ouContractedInterpolation κ c t x) -
      euclideanRadius (ouContractedInterpolation κ c t x0) ≤
    euclideanRadius
      (ouContractedInterpolation κ c t x -
        ouContractedInterpolation κ c t x0) at hreverse
  unfold globalContractedRadialGap
  have hlowR :
      (t - (1 - t) * ouRetainedScale c) * Real.sqrt Q ≤
        euclideanRadius (ouContractedInterpolation κ c t x) :=
    (mul_le_mul_of_nonneg_left hxR hcoef).trans hlower
  have huppR :
      euclideanRadius (ouContractedInterpolation κ c t x0) ≤
        (t + (1 - t) * ouRetainedScale c) * Real.sqrt (Q - δ) :=
    hupper.trans (mul_le_mul_of_nonneg_left hx0R hplus0)
  linarith

/-- Squared kernel separation for the full outside continuum. -/
theorem radiusSquared_contracted_global_outside_lower
    {κ α c t Q δ : ℝ} {x0 x : ℝ × ℝ}
    (hQdef : Q = coreThreshold κ α)
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcoef : 0 ≤ t - (1 - t) * ouRetainedScale c)
    (hgap : 0 ≤ globalContractedRadialGap c t Q δ)
    (hmargin : radiusSquared x0 ≤ Q - δ)
    (hx : x ∈ (radialCore κ α)ᶜ) :
    globalContractedRadialGap c t Q δ ^ 2 ≤
      radiusSquared
        (ouContractedInterpolation κ c t x0 -
          ouContractedInterpolation κ c t x) := by
  have hnorm := contracted_global_outside_separation hQdef hQδ hδ hc0 hc1
    ht0 ht1 hcoef hmargin hx
  have hsquare := (sq_le_sq₀ hgap (euclideanRadius_nonneg _)).2 hnorm
  rw [euclideanRadius_sq] at hsquare
  rw [radiusSquared_sub_rev] at hsquare
  exact hsquare

/-- Direct separated-kernel control of the complete outside posterior
denominator.  No compact/tail cutoff appears. -/
theorem outsidePosteriorDenominator_le_global_separation
    {κ α c t Q δ : ℝ} {x0 : ℝ × ℝ}
    (hQdef : Q = coreThreshold κ α)
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hcoef : 0 ≤ t - (1 - t) * ouRetainedScale c)
    (hgap : 0 ≤ globalContractedRadialGap c t Q δ)
    (hmargin : radiusSquared x0 ≤ Q - δ) :
    outsidePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0) ≤
      separatedKernelUpperBound c t
        (globalContractedRadialGap c t Q δ ^ 2) := by
  have hk : Measurable (fun m : ℝ × ℝ =>
      posteriorAdditiveKernel c t m
        (ouContractedInterpolation κ c t x0)) := by
    unfold posteriorAdditiveKernel additiveGaussianKernel
      additiveGaussianKernelReal ouPosteriorVariance radiusSquared
    fun_prop
  unfold outsidePosteriorDenominator contractedOutsideMeasure
  rw [lintegral_map hk (measurable_ouContractedInterpolation κ c t)]
  calc
    (∫⁻ x in (radialCore κ α)ᶜ,
        posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x)
          (ouContractedInterpolation κ c t x0) ∂standardGaussianMeasure) ≤
        ∫⁻ _x in (radialCore κ α)ᶜ,
          separatedKernelUpperBound c t
            (globalContractedRadialGap c t Q δ ^ 2)
            ∂standardGaussianMeasure :=
      setLIntegral_mono'
        (VPSP.RadialTwistCoreOverlap.isClosed_radialCore κ α).measurableSet.compl
        fun x hx => posteriorAdditiveKernel_le_of_separation hc ht1
          (radiusSquared_contracted_global_outside_lower hQdef hQδ hδ hc.le hc1
            ht0 ht1.le hcoef hgap hmargin hx)
    _ = separatedKernelUpperBound c t
          (globalContractedRadialGap c t Q δ ^ 2) *
        standardGaussianMeasure (radialCore κ α)ᶜ := setLIntegral_const _ _
    _ ≤ separatedKernelUpperBound c t
          (globalContractedRadialGap c t Q δ ^ 2) * 1 := by
      gcongr
      calc
        standardGaussianMeasure (radialCore κ α)ᶜ ≤
            standardGaussianMeasure Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    _ = separatedKernelUpperBound c t
          (globalContractedRadialGap c t Q δ ^ 2) := mul_one _

end

end VPSP.RadialTwistGlobalTerminalSeparation

#print axioms VPSP.RadialTwistGlobalTerminalSeparation.terminal_global_outside_separation
#print axioms VPSP.RadialTwistGlobalTerminalSeparation.contracted_global_outside_separation
#print axioms VPSP.RadialTwistGlobalTerminalSeparation.outsidePosteriorDenominator_le_global_separation
