import Research.NoiseSelectedRectification.RadialTwistLocalCorePosterior
import Research.NoiseSelectedRectification.RadialTwistCausticLaw

/-!
# Terminal separation and Gaussian tightness of the radial outside branch

For a source point strictly inside the radial core, this file splits the
actual core complement into a bounded part and a Gaussian tail.  The closure
of the bounded part is compact.  Injectivity of the terminal radial twist then
gives a strictly positive, attained target-centre separation on that compact
set.  An explicit endpoint-drift estimate promotes this to a uniform
separation for `t` sufficiently close to one.

The tail is controlled by the exact planar Gaussian radial-tail law.  These
are the geometric and tightness atoms required by `PosteriorSeparationGate`;
they do not by themselves close the endpoint numerator/denominator quotient.
-/

namespace VPSP.RadialTwistTerminalOutsideTightness

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedInjectivity
open VPSP.RadialTwistOUCoreBoundaryLayer
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistCausticLaw
open VPSP.PosteriorSeparationGate
open VPSP.PlanarEnergyNormBridge

noncomputable section

/-- Closed compact enlargement of the bounded outside branch.  The actual
outside branch uses a strict lower radial inequality and is a subset. -/
def closedOutsideCap (κ α R : ℝ) : Set (ℝ × ℝ) :=
  Metric.closedBall (0, 0) R ∩
    {x | coreThreshold κ α ≤ radiusSquared x}

/-- The actual outside branch inside the product-norm ball. -/
def boundedOutsideSource (κ α R : ℝ) : Set (ℝ × ℝ) :=
  (radialCore κ α)ᶜ ∩ Metric.closedBall (0, 0) R

/-- The remaining actual outside branch. -/
def tailOutsideSource (κ α R : ℝ) : Set (ℝ × ℝ) :=
  (radialCore κ α)ᶜ ∩ (Metric.closedBall (0, 0) R)ᶜ

/-- Posterior denominator carried by the bounded outside source branch. -/
def boundedOutsidePosteriorDenominator
    (κ α c t R : ℝ) (z : ℝ × ℝ) : ENNReal :=
  ∫⁻ x in boundedOutsideSource κ α R,
    posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z
      ∂standardGaussianMeasure

/-- Posterior denominator carried by the unbounded outside source branch. -/
def tailOutsidePosteriorDenominator
    (κ α c t R : ℝ) (z : ℝ × ℝ) : ENNReal :=
  ∫⁻ x in tailOutsideSource κ α R,
    posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z
      ∂standardGaussianMeasure

theorem isCompact_closedOutsideCap (κ α R : ℝ) :
    IsCompact (closedOutsideCap κ α R) := by
  unfold closedOutsideCap
  apply (isCompact_closedBall (0, 0) R).inter_right
  exact isClosed_le continuous_const (by unfold radiusSquared; fun_prop)

theorem measurableSet_boundedOutsideSource (κ α R : ℝ) :
    MeasurableSet (boundedOutsideSource κ α R) := by
  unfold boundedOutsideSource
  exact (VPSP.RadialTwistCoreOverlap.isClosed_radialCore κ α).measurableSet.compl.inter
    measurableSet_closedBall

theorem measurableSet_tailOutsideSource (κ α R : ℝ) :
    MeasurableSet (tailOutsideSource κ α R) := by
  unfold tailOutsideSource
  exact (VPSP.RadialTwistCoreOverlap.isClosed_radialCore κ α).measurableSet.compl.inter
    measurableSet_closedBall.compl

theorem boundedOutsideSource_subset_closedOutsideCap (κ α R : ℝ) :
    boundedOutsideSource κ α R ⊆ closedOutsideCap κ α R := by
  rintro x ⟨hxout, hxball⟩
  refine ⟨hxball, ?_⟩
  change coreThreshold κ α ≤ radiusSquared x
  change ¬ radiusSquared x ≤ coreThreshold κ α at hxout
  exact le_of_lt (lt_of_not_ge hxout)

theorem outsideSource_eq_bounded_union_tail (κ α R : ℝ) :
    (radialCore κ α)ᶜ =
      boundedOutsideSource κ α R ∪ tailOutsideSource κ α R := by
  ext x
  by_cases hball : x ∈ Metric.closedBall (0, 0) R <;>
    simp [boundedOutsideSource, tailOutsideSource]

theorem disjoint_boundedOutsideSource_tailOutsideSource (κ α R : ℝ) :
    Disjoint (boundedOutsideSource κ α R) (tailOutsideSource κ α R) := by
  rw [Set.disjoint_left]
  intro x hbounded htail
  exact htail.2 hbounded.2

/-- Exact source-side compact/tail decomposition of the concrete outside
posterior denominator. -/
theorem outsidePosteriorDenominator_eq_bounded_add_tail
    (κ α c t R : ℝ) (z : ℝ × ℝ) :
    outsidePosteriorDenominator κ α c t z =
      boundedOutsidePosteriorDenominator κ α c t R z +
        tailOutsidePosteriorDenominator κ α c t R z := by
  have hk : Measurable (fun m : ℝ × ℝ =>
      posteriorAdditiveKernel c t m z) := by
    unfold posteriorAdditiveKernel additiveGaussianKernel
      additiveGaussianKernelReal ouPosteriorVariance radiusSquared
    fun_prop
  unfold outsidePosteriorDenominator contractedOutsideMeasure
    boundedOutsidePosteriorDenominator tailOutsidePosteriorDenominator
  rw [lintegral_map hk (measurable_ouContractedInterpolation κ c t)]
  rw [outsideSource_eq_bounded_union_tail κ α R]
  exact lintegral_union (measurableSet_tailOutsideSource κ α R)
    (disjoint_boundedOutsideSource_tailOutsideSource κ α R)

/-- On any nonempty bounded outside cap, the terminal radial twist has an
attained strictly positive distance from the image of a strict core-interior
base point. -/
theorem exists_terminal_compact_separation
    {κ α δ R : ℝ} {x0 : ℝ × ℝ}
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hne : (closedOutsideCap κ α R).Nonempty) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ x ∈ closedOutsideCap κ α R,
      eta ≤ ‖affineRadialTwist κ x0 - affineRadialTwist κ x‖ := by
  let f : (ℝ × ℝ) → ℝ := fun x =>
    ‖affineRadialTwist κ x0 - affineRadialTwist κ x‖
  have hf : Continuous f := by
    unfold f
    exact continuous_const.sub
      (VPSP.RadialTwistPositiveNoiseNumerator.continuous_affineRadialTwist κ) |>.norm
  obtain ⟨xmin, hxmin, hmin⟩ :=
    (isCompact_closedOutsideCap κ α R).exists_isMinOn hne hf.continuousOn
  have hneSource : xmin ≠ x0 := by
    intro heq
    subst xmin
    have hlower : coreThreshold κ α ≤ radiusSquared x0 := hxmin.2
    linarith
  have hpositive : 0 < f xmin := by
    rw [norm_pos_iff]
    intro heq
    apply hneSource
    exact (affineRadialTwist_bijective κ).injective (sub_eq_zero.mp heq).symm
  refine ⟨f xmin, hpositive, ?_⟩
  intro x hx
  exact hmin hx

/-- Endpoint drift of one contracted centre is at most three times its source
norm times `1-t`.  The constant honestly bridges the product max norm and the
Euclidean-radius-preserving radial twist. -/
theorem contractedCentre_terminal_drift_le
    {κ c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ht : t ≤ 1)
    (x : ℝ × ℝ) :
    ‖ouContractedInterpolation κ c t x - affineRadialTwist κ x‖ ≤
      3 * (1 - t) * ‖x‖ := by
  rw [norm_ouContractedInterpolation_base_sub_target ht]
  have hs := ouRetainedScale_mem_Icc hc0 hc1
  have hinner :
      ‖ouRetainedScale c • x - affineRadialTwist κ x‖ ≤ 3 * ‖x‖ := by
    calc
      ‖ouRetainedScale c • x - affineRadialTwist κ x‖ ≤
          ‖ouRetainedScale c • x‖ + ‖affineRadialTwist κ x‖ := norm_sub_le _ _
      _ ≤ ouRetainedScale c * ‖x‖ + 2 * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        gcongr
        exact norm_affineRadialTwist_le_two κ x
      _ ≤ 1 * ‖x‖ + 2 * ‖x‖ := by
        gcongr
        exact hs.2
      _ = 3 * ‖x‖ := by ring
  exact (mul_le_mul_of_nonneg_left hinner (sub_nonneg.mpr ht)).trans_eq (by ring)

/-- A compact terminal gap remains a uniform positive gap for contracted
centres near `t=1`.  The endpoint closeness condition is explicit, avoiding
an opaque appeal to uniform continuity. -/
theorem compact_separation_persists_near_terminal
    {κ α c t R eta : ℝ} {x0 : ℝ × ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht1 : t ≤ 1) (heta : 0 < eta)
    (hterminal : ∀ x ∈ closedOutsideCap κ α R,
      eta ≤ ‖affineRadialTwist κ x0 - affineRadialTwist κ x‖)
    (hclose : 6 * (1 - t) * (‖x0‖ + R) ≤ eta) :
    ∀ x ∈ closedOutsideCap κ α R,
      eta ^ 2 / 4 ≤ radiusSquared
        (ouContractedInterpolation κ c t x0 -
          ouContractedInterpolation κ c t x) := by
  intro x hx
  have hxnorm : ‖x‖ ≤ R := by
    have hxball := hx.1
    change dist x 0 ≤ R at hxball
    simpa [dist_zero] using hxball
  have hx0drift := contractedCentre_terminal_drift_le (κ := κ) hc0 hc1 ht1 x0
  have hxdrift := contractedCentre_terminal_drift_le (κ := κ) hc0 hc1 ht1 x
  have hperturb :
      ‖(ouContractedInterpolation κ c t x0 -
            ouContractedInterpolation κ c t x) -
          (affineRadialTwist κ x0 - affineRadialTwist κ x)‖ ≤
        3 * (1 - t) * (‖x0‖ + R) := by
    calc
      ‖(ouContractedInterpolation κ c t x0 -
            ouContractedInterpolation κ c t x) -
          (affineRadialTwist κ x0 - affineRadialTwist κ x)‖ =
          ‖(ouContractedInterpolation κ c t x0 - affineRadialTwist κ x0) -
            (ouContractedInterpolation κ c t x - affineRadialTwist κ x)‖ := by
              congr 1
              abel
      _ ≤ ‖ouContractedInterpolation κ c t x0 - affineRadialTwist κ x0‖ +
          ‖ouContractedInterpolation κ c t x - affineRadialTwist κ x‖ :=
            norm_sub_le _ _
      _ ≤ 3 * (1 - t) * ‖x0‖ + 3 * (1 - t) * ‖x‖ :=
        add_le_add hx0drift hxdrift
      _ ≤ 3 * (1 - t) * ‖x0‖ + 3 * (1 - t) * R := by
        gcongr
      _ = 3 * (1 - t) * (‖x0‖ + R) := by ring
  have htarget := hterminal x hx
  have hnormlower : eta / 2 ≤
      ‖ouContractedInterpolation κ c t x0 -
        ouContractedInterpolation κ c t x‖ := by
    have htri := norm_le_norm_add_norm_sub
      (ouContractedInterpolation κ c t x0 -
        ouContractedInterpolation κ c t x)
      (affineRadialTwist κ x0 - affineRadialTwist κ x)
    nlinarith
  have hradius := productNormSq_le_radiusSquared
    (ouContractedInterpolation κ c t x0 -
      ouContractedInterpolation κ c t x)
  have hsquare : (eta / 2) ^ 2 ≤
      ‖ouContractedInterpolation κ c t x0 -
        ouContractedInterpolation κ c t x‖ ^ 2 :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hnormlower
  nlinarith

/-- The actual bounded outside branch inherits the compact separation. -/
theorem bounded_outside_uniform_separation
    {κ α c t R eta : ℝ} {x0 : ℝ × ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht1 : t ≤ 1) (heta : 0 < eta)
    (hterminal : ∀ x ∈ closedOutsideCap κ α R,
      eta ≤ ‖affineRadialTwist κ x0 - affineRadialTwist κ x‖)
    (hclose : 6 * (1 - t) * (‖x0‖ + R) ≤ eta) :
    ∀ x ∈ boundedOutsideSource κ α R,
      eta ^ 2 / 4 ≤ radiusSquared
        (ouContractedInterpolation κ c t x0 -
          ouContractedInterpolation κ c t x) := by
  intro x hx
  exact compact_separation_persists_near_terminal hc0 hc1 ht1 heta
    hterminal hclose x (boundedOutsideSource_subset_closedOutsideCap κ α R hx)

/-- `PosteriorSeparationGate` applied to the actual bounded radial branch. -/
theorem boundedOutsidePosteriorDenominator_le_separated
    {κ α c t R eta : ℝ} {x0 : ℝ × ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht1 : t < 1) (heta : 0 < eta)
    (hterminal : ∀ x ∈ closedOutsideCap κ α R,
      eta ≤ ‖affineRadialTwist κ x0 - affineRadialTwist κ x‖)
    (hclose : 6 * (1 - t) * (‖x0‖ + R) ≤ eta) :
    boundedOutsidePosteriorDenominator κ α c t R
        (ouContractedInterpolation κ c t x0) ≤
      separatedKernelUpperBound c t (eta ^ 2 / 4) := by
  have hsep := bounded_outside_uniform_separation
    hc.le hc1 ht1.le heta hterminal hclose
  unfold boundedOutsidePosteriorDenominator
  calc
    (∫⁻ x in boundedOutsideSource κ α R,
        posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x)
          (ouContractedInterpolation κ c t x0) ∂standardGaussianMeasure) ≤
        ∫⁻ _x in boundedOutsideSource κ α R,
          separatedKernelUpperBound c t (eta ^ 2 / 4)
            ∂standardGaussianMeasure :=
      setLIntegral_mono' (measurableSet_boundedOutsideSource κ α R) fun x hx =>
        posteriorAdditiveKernel_le_of_separation hc ht1 (hsep x hx)
    _ = separatedKernelUpperBound c t (eta ^ 2 / 4) *
        standardGaussianMeasure (boundedOutsideSource κ α R) :=
      setLIntegral_const _ _
    _ ≤ separatedKernelUpperBound c t (eta ^ 2 / 4) * 1 := by
      gcongr
      calc
        standardGaussianMeasure (boundedOutsideSource κ α R) ≤
            standardGaussianMeasure Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    _ = separatedKernelUpperBound c t (eta ^ 2 / 4) := mul_one _

/-- Points outside the product-norm ball lie in the radial tail at squared
radius `R^2`. -/
theorem outside_closedBall_subset_openRadialTail_sq
    {R : ℝ} (hR : 0 ≤ R) :
    (Metric.closedBall (0, 0) R)ᶜ ⊆ openRadialTail (R ^ 2) := by
  intro x hx
  have hnorm : R < ‖x‖ := by
    change ¬ dist x 0 ≤ R at hx
    simpa [dist_zero, not_le] using hx
  have hsquare : R ^ 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  exact hsquare.trans_le (productNormSq_le_radiusSquared x)

/-- Exact Gaussian tightness control for the unbounded outside remainder. -/
theorem standardGaussianMeasure_tailOutsideSource_le
    {κ α R : ℝ} (hR : 0 ≤ R) :
    standardGaussianMeasure (tailOutsideSource κ α R) ≤
      ENNReal.ofReal (Real.exp (-(R ^ 2) / 2)) := by
  calc
    standardGaussianMeasure (tailOutsideSource κ α R) ≤
        standardGaussianMeasure (openRadialTail (R ^ 2)) :=
      measure_mono fun x hx => outside_closedBall_subset_openRadialTail_sq hR hx.2
    _ = ENNReal.ofReal (Real.exp (-(R ^ 2) / 2)) :=
      standardGaussianMeasure_openRadialTail (R ^ 2) (sq_nonneg R)

/-- The unbounded outside posterior branch is controlled by Gaussian
tightness times the global kernel height. -/
theorem tailOutsidePosteriorDenominator_le
    {κ α c t R : ℝ} (hc : 0 < c) (ht : t < 1) (hR : 0 ≤ R)
    (z : ℝ × ℝ) :
    tailOutsidePosteriorDenominator κ α c t R z ≤
      posteriorKernelUpperBound c t *
        ENNReal.ofReal (Real.exp (-(R ^ 2) / 2)) := by
  unfold tailOutsidePosteriorDenominator
  calc
    (∫⁻ x in tailOutsideSource κ α R,
        posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure) ≤
        ∫⁻ _x in tailOutsideSource κ α R, posteriorKernelUpperBound c t
          ∂standardGaussianMeasure :=
      setLIntegral_mono' (measurableSet_tailOutsideSource κ α R) fun x _hx =>
        posteriorAdditiveKernel_le_upper hc ht _ _
    _ = posteriorKernelUpperBound c t *
        standardGaussianMeasure (tailOutsideSource κ α R) :=
      setLIntegral_const _ _
    _ ≤ posteriorKernelUpperBound c t *
        ENNReal.ofReal (Real.exp (-(R ^ 2) / 2)) :=
      mul_le_mul_right (standardGaussianMeasure_tailOutsideSource_le hR) _

/-- Concrete outside-continuum bound obtained by combining compact
separation with the exact Gaussian tail.  This is denominator control only;
the endpoint numerator still requires its own weighted tightness estimate. -/
theorem outsidePosteriorDenominator_le_compact_separation_add_tail
    {κ α c t R eta : ℝ} {x0 : ℝ × ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht1 : t < 1)
    (hR : 0 ≤ R) (heta : 0 < eta)
    (hterminal : ∀ x ∈ closedOutsideCap κ α R,
      eta ≤ ‖affineRadialTwist κ x0 - affineRadialTwist κ x‖)
    (hclose : 6 * (1 - t) * (‖x0‖ + R) ≤ eta) :
    outsidePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0) ≤
      separatedKernelUpperBound c t (eta ^ 2 / 4) +
        posteriorKernelUpperBound c t *
          ENNReal.ofReal (Real.exp (-(R ^ 2) / 2)) := by
  rw [outsidePosteriorDenominator_eq_bounded_add_tail κ α c t R]
  exact add_le_add
    (boundedOutsidePosteriorDenominator_le_separated hc hc1 ht1 heta
      hterminal hclose)
    (tailOutsidePosteriorDenominator_le hc ht1 hR _)

end

end VPSP.RadialTwistTerminalOutsideTightness

#print axioms VPSP.RadialTwistTerminalOutsideTightness.exists_terminal_compact_separation
#print axioms VPSP.RadialTwistTerminalOutsideTightness.compact_separation_persists_near_terminal
#print axioms VPSP.RadialTwistTerminalOutsideTightness.standardGaussianMeasure_tailOutsideSource_le
#print axioms VPSP.RadialTwistTerminalOutsideTightness.outsidePosteriorDenominator_le_compact_separation_add_tail
