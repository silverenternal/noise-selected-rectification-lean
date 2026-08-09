import Research.NoiseSelectedRectification.RadialTwistPreterminalMidpointFixedEvidence
import Research.NoiseSelectedRectification.RadialTwistMidpointAdaptiveTubeSeries
import Research.NoiseSelectedRectification.RadialTwistPreterminalThreeWayQuotientLimit

/-!
# Fixed-partition midpoint scalar components

This file starts the scalar half of the N5 midpoint calibration.  The point is
deliberately narrow: it transports the scale-correct high-energy estimate to
the *literal fixed regular label*.  The proof first locates the shrinking
low-energy set in the fixed caustic/exterior side of the physical partition;
it never renames an adaptive tube as `regular`.

The caustic and exterior component limits still require their own symmetric-
difference calculations against the positive and negative circle families.
-/

namespace VPSP.RadialTwistPreterminalMidpointScalarComponents

open Filter Set MeasureTheory
open scoped Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistPreterminalPhysicalAllocation
open VPSP.RadialTwistPreterminalPhysicalComponents
open VPSP.RadialTwistPreterminalThreeWayQuotient
open VPSP.RadialTwistMidpointLowEnergyWideningCover
open VPSP.RadialTwistMidpointAdaptiveTubeSeries
open VPSP.RadialTwistPreterminalMidpointTubeBridge
open VPSP.RadialTwistMidpointExpandingCompactGapAudit
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistMidpointCausticTailSchedule
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistBalancedPhaseGeometry
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistMidpointCausticVelocityAssembly
open VPSP.RadialTwistPreterminalMidpointFixedEvidence
open VPSP.RadialTwistMidpointCircleSeriesTannery
open VPSP.RadialTwistPreterminalPhysicalSymmetry
open VPSP.RadialTwistPreterminalThreeWayQuotientLimit
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.PosteriorMultibranchQuotient
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus

noncomputable section

/-- The adaptive origin branch is always in the literal bounded exterior once
the adaptive squared-radius width is nonnegative. -/
theorem midpointAdaptiveOriginBranch_subset_preterminalExterior
    {epsilon : ℝ} (hwidth : 0 ≤ midpointAdaptiveSquaredRadiusWidth epsilon) :
    midpointAdaptiveOriginBranch epsilon ⊆ preterminalExteriorSourceSet := by
  intro x hx
  change radiusSquared x < 4
  change radiusSquared x < 1 - midpointAdaptiveSquaredRadiusWidth epsilon at hx
  linarith

/-- The actual low-energy widening is eventually contained in the fixed
caustic/exterior side of the physical allocation.  This combines the
origin-branch inclusion with the previously proved all-integer tube bridge. -/
theorem eventually_midpointLowEnergyWidening_subset_caustic_union_exterior :
    ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      midpointLowEnergyWidening Real.pi epsilon ⊆
        preterminalCausticSourceSet Real.pi ∪ preterminalExteriorSourceSet := by
  have hscale : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      midpointLowEnergyScale epsilon ≤ 1 / 12 := by
    have hsquare := midpointLowEnergyScale_sq_tendsto_zero.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 / 12) ^ 2))
    filter_upwards [hsquare,
      Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with epsilon hs hepsilon
    have hnonneg : 0 ≤ midpointLowEnergyScale epsilon :=
      (midpointLowEnergyScale_pos hepsilon.1
        (lt_of_le_of_lt hepsilon.2 (by norm_num))).le
    exact ((sq_lt_sq₀ hnonneg (by norm_num)).mp hs).le
  have hwidth_nonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      0 ≤ midpointAdaptiveSquaredRadiusWidth epsilon := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with epsilon hepsilon
    exact midpointAdaptiveSquaredRadiusWidth_nonneg hepsilon.1
      (lt_of_le_of_lt hepsilon.2 (by norm_num))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    hscale, hwidth_nonneg,
    eventually_midpointAdaptiveCausticTubeUnion_subset_caustic_union_exterior]
    with epsilon hepsilon hscale hwidth hcaustic
  intro x hx
  have hcover := midpointLowEnergyWidening_subset_adaptive_cover
    hepsilon.1 hepsilon.2 hscale hx
  rcases hcover with horigin | htube
  · exact Or.inr (midpointAdaptiveOriginBranch_subset_preterminalExterior hwidth horigin)
  · exact hcaustic htube

/-- Hence the fixed regular region is eventually disjoint from the actual
low-energy widening, so it lies in the high-energy complement on which the
scale-correct kernel estimate is already available. -/
theorem eventually_preterminalRegular_subset_midpointHighEnergyComplement :
    ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      preterminalRegularSourceSet Real.pi ⊆ midpointHighEnergyComplement epsilon := by
  filter_upwards [eventually_midpointLowEnergyWidening_subset_caustic_union_exterior]
    with epsilon hlow
  intro x hxregular hxlowenergy
  rcases hlow hxlowenergy with hcaustic | hexterior
  · exact (disjoint_preterminalRegular_caustic Real.pi).le_bot ⟨hxregular, hcaustic⟩
  · exact (disjoint_preterminalExterior_regular Real.pi).le_bot ⟨hexterior, hxregular⟩

/-- On every literal source region, the midpoint rescaled integral is exactly
epsilon times the matching true scalar posterior component. -/
theorem midpointRescaledIntegral_eq_epsilon_mul_preterminalScalarPart
    (epsilon : ℝ) (part : PreterminalPhysicalPart) :
    (∫ x in preterminalPhysicalSource Real.pi part,
      midpointRescaledDenominatorIntegrand Real.pi epsilon x
      ∂standardGaussianMeasure) =
      epsilon * preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
        (0 : ℝ × ℝ) part := by
  rw [show midpointRescaledDenominatorIntegrand Real.pi epsilon = fun x =>
      epsilon * additiveGaussianKernelReal
        (ouPosteriorVariance (epsilon ^ 2) (1 / 2 : ℝ))
        (ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ) x) 0 by
      rfl]
  rw [integral_const_mul]
  rfl

/-- The epsilon-scaled scalar evidence of the fixed regular label vanishes at
the midpoint.  This is a component-level statement about the named physical
partition, not a conclusion about an adaptive ``good'' set. -/
theorem epsilon_mul_preterminalRegularScalarPart_tendsto_zero :
    Tendsto
      (fun epsilon : ℝ => epsilon * preterminalScalarPart Real.pi (epsilon ^ 2)
        (1 / 2 : ℝ) (0 : ℝ × ℝ) .regular)
      (𝓝[>] 0) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      0 ≤ epsilon * preterminalScalarPart Real.pi (epsilon ^ 2)
        (1 / 2 : ℝ) (0 : ℝ × ℝ) .regular := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    rw [← midpointRescaledIntegral_eq_epsilon_mul_preterminalScalarPart epsilon .regular]
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun x => by
      unfold midpointRescaledDenominatorIntegrand
      exact mul_nonneg hepsilon.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon) (by norm_num)) _ _)
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      epsilon * preterminalScalarPart Real.pi (epsilon ^ 2)
        (1 / 2 : ℝ) (0 : ℝ × ℝ) .regular ≤ (2 / Real.pi) * epsilon := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
      eventually_preterminalRegular_subset_midpointHighEnergyComplement]
      with epsilon hepsilon hregular
    rw [← midpointRescaledIntegral_eq_epsilon_mul_preterminalScalarPart epsilon .regular]
    have hintegrable := integrable_midpointRescaledDenominatorIntegrand
      (κ := Real.pi) hepsilon.1
    have hnonnegHigh : 0 ≤ᵐ[standardGaussianMeasure.restrict
        (midpointHighEnergyComplement epsilon)]
        midpointRescaledDenominatorIntegrand Real.pi epsilon := by
      filter_upwards with x
      change (0 : ℝ) ≤ midpointRescaledDenominatorIntegrand Real.pi epsilon x
      unfold midpointRescaledDenominatorIntegrand
      exact mul_nonneg hepsilon.1.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon.1) (by norm_num)) _ _)
    calc
      (∫ x in preterminalRegularSourceSet Real.pi,
          midpointRescaledDenominatorIntegrand Real.pi epsilon x
          ∂standardGaussianMeasure) ≤
          ∫ x in midpointHighEnergyComplement epsilon,
            midpointRescaledDenominatorIntegrand Real.pi epsilon x
            ∂standardGaussianMeasure := by
        apply MeasureTheory.setIntegral_mono_set hintegrable.integrableOn
        · exact hnonnegHigh
        · exact Filter.Eventually.of_forall fun x hx => hregular hx
      _ ≤ (2 / Real.pi) * epsilon :=
        setIntegral_midpointHighEnergyComplement_le hepsilon.1 hepsilon.2
  have hlim : Tendsto (fun epsilon : ℝ => (2 / Real.pi) * epsilon)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
  exact squeeze_zero' hnonneg hupper hlim

/-- The positive-index subfamily of the adaptive midpoint tubes.  It is kept
separate from the all-integer family because only this subfamily belongs to
the fixed caustic label; the negative finite prefix belongs to `exterior`. -/
def midpointAdaptivePositiveTubeUnion (epsilon : ℝ) : Set (ℝ × ℝ) :=
  ⋃ n : ℕ, midpointAdaptiveIntegerPhaseTube epsilon (n : ℤ)

theorem measurableSet_midpointAdaptivePositiveTubeUnion (epsilon : ℝ) :
    MeasurableSet (midpointAdaptivePositiveTubeUnion epsilon) := by
  unfold midpointAdaptivePositiveTubeUnion
  exact MeasurableSet.iUnion fun n =>
    measurableSet_midpointAdaptiveIntegerPhaseTube epsilon (n : ℤ)

/-- The actual positive adaptive tube union has exactly the positive
circle-series integral; this is an equality of source integrals, not merely a
coordinate-series identification. -/
theorem integral_midpointAdaptivePositiveTubeUnion_eq_series
    {epsilon : ℝ} (hepsilon : epsilon ∈ Ioc (0 : ℝ) (1 / 2))
    (hwidth : midpointAdaptiveSquaredRadiusWidth epsilon ≤ 1 / 2) :
    (∫ x in midpointAdaptivePositiveTubeUnion epsilon,
      midpointRescaledDenominatorIntegrand Real.pi epsilon x
      ∂standardGaussianMeasure) =
      ∑' n : ℕ, adaptivePhysicalIntegerCircleContribution (n : ℤ) epsilon := by
  unfold midpointAdaptivePositiveTubeUnion
  calc
    (∫ x in ⋃ n : ℕ, midpointAdaptiveIntegerPhaseTube epsilon (n : ℤ),
        midpointRescaledDenominatorIntegrand Real.pi epsilon x
        ∂standardGaussianMeasure) =
        ∑' n : ℕ, ∫ x in midpointAdaptiveIntegerPhaseTube epsilon (n : ℤ),
          midpointRescaledDenominatorIntegrand Real.pi epsilon x
          ∂standardGaussianMeasure := by
      apply MeasureTheory.integral_iUnion
      · exact fun n => measurableSet_midpointAdaptiveIntegerPhaseTube epsilon (n : ℤ)
      · intro m n hmn
        exact disjoint_midpointAdaptiveIntegerPhaseTube
          (lt_of_le_of_lt hwidth (by norm_num)) (by exact_mod_cast hmn)
      · exact (integrable_midpointRescaledDenominatorIntegrand hepsilon.1).integrableOn
    _ = _ := by
      apply tsum_congr
      intro n
      rw [midpointAdaptiveIntegerPhaseTube_eq_sourceTube hwidth]
      change adaptivePhysicalIntegerCircleSourceContribution (n : ℤ) epsilon = _
      exact adaptivePhysicalIntegerCircleSourceContribution_eq_coordinate
        hepsilon hwidth (n : ℤ)

theorem integral_midpointAdaptivePositiveTubeUnion_tendsto :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ x in midpointAdaptivePositiveTubeUnion epsilon,
          midpointRescaledDenominatorIntegrand Real.pi epsilon x
          ∂standardGaussianMeasure)
      (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, oneCircleFullTubeCoefficient Real.pi
        (Real.sqrt (positiveCausticRadiusSq Real.pi n)))) := by
  have hwidth : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      midpointAdaptiveSquaredRadiusWidth epsilon ≤ 1 / 2 :=
    midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  apply adaptivePositiveIntegerCircleSeries_tendsto.congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), hwidth]
    with epsilon hepsilon hwidth
  exact (integral_midpointAdaptivePositiveTubeUnion_eq_series hepsilon hwidth).symm

/-- Inside the fixed caustic label, every sufficiently low-energy point is in
the positive adaptive tube family.  The origin branch and negative tube
family are separately excluded by the literal physical disjointness. -/
theorem eventually_lowEnergy_inter_caustic_subset_positiveAdaptive :
    ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      midpointLowEnergyWidening Real.pi epsilon ∩ preterminalCausticSourceSet Real.pi ⊆
        midpointAdaptivePositiveTubeUnion epsilon := by
  have hscale : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      midpointLowEnergyScale epsilon ≤ 1 / 12 := by
    have hsquare := midpointLowEnergyScale_sq_tendsto_zero.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 / 12) ^ 2))
    filter_upwards [hsquare,
      Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with epsilon hs hepsilon
    have hnonneg : 0 ≤ midpointLowEnergyScale epsilon :=
      (midpointLowEnergyScale_pos hepsilon.1
        (lt_of_le_of_lt hepsilon.2 (by norm_num))).le
    exact ((sq_lt_sq₀ hnonneg (by norm_num)).mp hs).le
  have hwidth : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      midpointAdaptiveSquaredRadiusWidth epsilon ≤ 1 / 2 :=
    midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hwidth_nonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      0 ≤ midpointAdaptiveSquaredRadiusWidth epsilon := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with epsilon hepsilon
    exact midpointAdaptiveSquaredRadiusWidth_nonneg hepsilon.1
      (lt_of_le_of_lt hepsilon.2 (by norm_num))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    hscale, hwidth, hwidth_nonneg] with epsilon hepsilon hscale hwidth hwidth_nonneg
  rintro x ⟨hlow, hcaustic⟩
  have hcover := midpointLowEnergyWidening_subset_adaptive_cover
    hepsilon.1 hepsilon.2 hscale hlow
  rcases hcover with horigin | htube
  · exact False.elim ((disjoint_preterminalExterior_caustic Real.pi_pos).le_bot
      ⟨midpointAdaptiveOriginBranch_subset_preterminalExterior hwidth_nonneg horigin,
        hcaustic⟩)
  · rcases Set.mem_iUnion.mp htube with ⟨n, hn⟩
    have hnnonneg : 0 ≤ n := by
      by_contra hnot
      have hexterior := midpointAdaptiveNegativeTube_subset_preterminalExterior hwidth n
        (lt_of_not_ge hnot) hn
      exact (disjoint_preterminalExterior_caustic Real.pi_pos).le_bot
        ⟨hexterior, hcaustic⟩
    refine Set.mem_iUnion.mpr ⟨n.toNat, ?_⟩
    simpa [Int.toNat_of_nonneg hnnonneg] using hn

/-- The fixed caustic remainder outside the positive adaptive tubes is
eventually high-energy. -/
theorem eventually_caustic_remainder_subset_midpointHighEnergyComplement :
    ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon ⊆
        midpointHighEnergyComplement epsilon := by
  filter_upwards [eventually_lowEnergy_inter_caustic_subset_positiveAdaptive]
    with epsilon hlow
  intro x hx henergy
  exact hx.2 (hlow ⟨henergy, hx.1⟩)

/-- Exact source-integral reassembly of the fixed caustic label into its
positive adaptive inner family and the literal remaining fixed band. -/
theorem integral_preterminalCaustic_eq_positiveAdaptive_add_remainder
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsubset : midpointAdaptivePositiveTubeUnion epsilon ⊆
      preterminalCausticSourceSet Real.pi) :
    (∫ x in preterminalCausticSourceSet Real.pi,
      midpointRescaledDenominatorIntegrand Real.pi epsilon x
      ∂standardGaussianMeasure) =
      (∫ x in midpointAdaptivePositiveTubeUnion epsilon,
        midpointRescaledDenominatorIntegrand Real.pi epsilon x
        ∂standardGaussianMeasure) +
      ∫ x in preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon,
        midpointRescaledDenominatorIntegrand Real.pi epsilon x
        ∂standardGaussianMeasure := by
  let f := midpointRescaledDenominatorIntegrand Real.pi epsilon
  have hleft : MeasurableSet (midpointAdaptivePositiveTubeUnion epsilon) :=
    measurableSet_midpointAdaptivePositiveTubeUnion epsilon
  have hright : MeasurableSet
      (preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon) :=
    (measurableSet_preterminalCausticSourceSet Real.pi).diff hleft
  have hdisjoint : Disjoint (midpointAdaptivePositiveTubeUnion epsilon)
      (preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon) :=
    Set.disjoint_sdiff_right
  have hunion : midpointAdaptivePositiveTubeUnion epsilon ∪
      (preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon) =
        preterminalCausticSourceSet Real.pi := by
    exact Set.union_sdiff_cancel hsubset
  have hintegrable : Integrable f standardGaussianMeasure :=
    integrable_midpointRescaledDenominatorIntegrand hepsilon
  have hsplit := MeasureTheory.setIntegral_union hdisjoint hright
    hintegrable.integrableOn hintegrable.integrableOn
  rw [hunion] at hsplit
  simpa [f] using hsplit

/-- The leftover portion of the literal fixed caustic label contributes zero
at the codimension-one evidence scale. -/
theorem caustic_remainder_integral_tendsto_zero :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ x in preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon,
          midpointRescaledDenominatorIntegrand Real.pi epsilon x
          ∂standardGaussianMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      0 ≤ ∫ x in preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon,
        midpointRescaledDenominatorIntegrand Real.pi epsilon x
        ∂standardGaussianMeasure := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun x => by
      unfold midpointRescaledDenominatorIntegrand
      exact mul_nonneg hepsilon.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon) (by norm_num)) _ _)
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      (∫ x in preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon,
          midpointRescaledDenominatorIntegrand Real.pi epsilon x
          ∂standardGaussianMeasure) ≤ (2 / Real.pi) * epsilon := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
      eventually_caustic_remainder_subset_midpointHighEnergyComplement]
      with epsilon hepsilon hsubset
    have hintegrable := integrable_midpointRescaledDenominatorIntegrand
      (κ := Real.pi) hepsilon.1
    have hnonnegHigh : 0 ≤ᵐ[standardGaussianMeasure.restrict
        (midpointHighEnergyComplement epsilon)]
        midpointRescaledDenominatorIntegrand Real.pi epsilon := by
      filter_upwards with x
      change (0 : ℝ) ≤ midpointRescaledDenominatorIntegrand Real.pi epsilon x
      unfold midpointRescaledDenominatorIntegrand
      exact mul_nonneg hepsilon.1.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon.1) (by norm_num)) _ _)
    calc
      (∫ x in preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon,
          midpointRescaledDenominatorIntegrand Real.pi epsilon x
          ∂standardGaussianMeasure) ≤
          ∫ x in midpointHighEnergyComplement epsilon,
            midpointRescaledDenominatorIntegrand Real.pi epsilon x
            ∂standardGaussianMeasure := by
        apply MeasureTheory.setIntegral_mono_set hintegrable.integrableOn hnonnegHigh
        exact Filter.Eventually.of_forall fun x hx => hsubset hx
      _ ≤ (2 / Real.pi) * epsilon :=
        setIntegral_midpointHighEnergyComplement_le hepsilon.1 hepsilon.2
  have hlim : Tendsto (fun epsilon : ℝ => (2 / Real.pi) * epsilon)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
  exact squeeze_zero' hnonneg hupper hlim

/-- The epsilon-scaled scalar evidence of the literal fixed caustic label is
the positive circle-series coefficient.  The equality is assembled from a
fixed-label decomposition plus a separately negligible remainder. -/
theorem epsilon_mul_preterminalCausticScalarPart_tendsto :
    Tendsto
      (fun epsilon : ℝ => epsilon * preterminalScalarPart Real.pi (epsilon ^ 2)
        (1 / 2 : ℝ) (0 : ℝ × ℝ) .caustic)
      (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, oneCircleFullTubeCoefficient Real.pi
        (Real.sqrt (positiveCausticRadiusSq Real.pi n)))) := by
  have hsum := integral_midpointAdaptivePositiveTubeUnion_tendsto.add
    caustic_remainder_integral_tendsto_zero
  have hsum' : Tendsto
      (fun epsilon : ℝ =>
        (∫ x in midpointAdaptivePositiveTubeUnion epsilon,
          midpointRescaledDenominatorIntegrand Real.pi epsilon x
          ∂standardGaussianMeasure) +
        ∫ x in preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon,
          midpointRescaledDenominatorIntegrand Real.pi epsilon x
          ∂standardGaussianMeasure)
      (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, oneCircleFullTubeCoefficient Real.pi
        (Real.sqrt (positiveCausticRadiusSq Real.pi n)))) := by
    simpa using hsum
  have heq :
      (fun epsilon : ℝ => epsilon * preterminalScalarPart Real.pi (epsilon ^ 2)
        (1 / 2 : ℝ) (0 : ℝ × ℝ) .caustic) =ᶠ[𝓝[>] 0]
      (fun epsilon : ℝ =>
        (∫ x in midpointAdaptivePositiveTubeUnion epsilon,
          midpointRescaledDenominatorIntegrand Real.pi epsilon x
          ∂standardGaussianMeasure) +
        ∫ x in preterminalCausticSourceSet Real.pi \ midpointAdaptivePositiveTubeUnion epsilon,
          midpointRescaledDenominatorIntegrand Real.pi epsilon x
          ∂standardGaussianMeasure) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
      eventually_iUnion_midpointAdaptivePositiveTubes_subset_preterminalCaustic]
      with epsilon hepsilon hsubset
    rw [← midpointRescaledIntegral_eq_epsilon_mul_preterminalScalarPart epsilon .caustic]
    exact integral_preterminalCaustic_eq_positiveAdaptive_add_remainder hepsilon.1 hsubset
  exact hsum'.congr' heq.symm

/-- The remaining fixed exterior component is determined from the exact common
partition only after the regular and caustic component limits have each been
proved on their own.  This is algebra on the genuine three-way evidence, not
a replacement of the exterior by a selected finite tube family. -/
theorem epsilon_mul_preterminalExteriorScalarPart_tendsto :
    Tendsto
      (fun epsilon : ℝ => epsilon * preterminalScalarPart Real.pi (epsilon ^ 2)
        (1 / 2 : ℝ) (0 : ℝ × ℝ) .exterior)
      (𝓝[>] 0)
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos -
        ∑' n : ℕ, oneCircleFullTubeCoefficient Real.pi
          (Real.sqrt (positiveCausticRadiusSq Real.pi n)))) := by
  have hsum := epsilon_mul_fixedPhysicalScalarSum_tendsto_existingLimit
  have hregular := epsilon_mul_preterminalRegularScalarPart_tendsto_zero
  have hcaustic := epsilon_mul_preterminalCausticScalarPart_tendsto
  have hlimit := hsum.sub hregular |>.sub hcaustic
  have heq :
      (fun epsilon : ℝ => epsilon * preterminalScalarPart Real.pi (epsilon ^ 2)
        (1 / 2 : ℝ) (0 : ℝ × ℝ) .exterior) =ᶠ[𝓝[>] 0]
      (fun epsilon : ℝ =>
        epsilon *
          (preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .regular +
            preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .caustic +
              preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .exterior) -
          epsilon * preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
            (0 : ℝ × ℝ) .regular -
          epsilon * preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
            (0 : ℝ × ℝ) .caustic) := by
    filter_upwards with epsilon
    ring
  have hlimit' : Tendsto
      (fun epsilon : ℝ =>
        epsilon *
          (preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .regular +
            preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .caustic +
              preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .exterior) -
          epsilon * preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
            (0 : ℝ × ℝ) .regular -
          epsilon * preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
            (0 : ℝ × ℝ) .caustic)
      (𝓝[>] 0)
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos - 0 -
        ∑' n : ℕ, oneCircleFullTubeCoefficient Real.pi
          (Real.sqrt (positiveCausticRadiusSq Real.pi n)))) := by
    simpa using hlimit
  simpa using hlimit'.congr' heq.symm

/-- Each fixed vector component remains exactly zero after the common
codimension-one scaling at the symmetric midpoint. -/
theorem tendsto_epsilon_smul_midpoint_preterminalVectorPart_zero
    (part : PreterminalPhysicalPart) :
    Tendsto
      (fun epsilon : ℝ => epsilon • preterminalVectorPart Real.pi (epsilon ^ 2)
        (1 / 2 : ℝ) (0 : ℝ × ℝ) part)
      (𝓝[>] 0) (𝓝 0) := by
  have heq :
      (fun epsilon : ℝ => epsilon • preterminalVectorPart Real.pi (epsilon ^ 2)
        (1 / 2 : ℝ) (0 : ℝ × ℝ) part) =ᶠ[𝓝[>] 0]
      (fun _epsilon : ℝ => (0 : ℝ × ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    rw [midpoint_preterminalVectorPart_zero (sq_pos_of_pos hepsilon) part]
    simp
  exact tendsto_const_nhds.congr' heq.symm

/-- The common-scale three-way gate now closes on the literal fixed physical
partition at the midpoint.  The conclusion is intentionally only this
preterminal, target-specific calibration; it does not assert terminal paths,
RLFs, or a time-uniform field limit. -/
theorem tendsto_midpoint_posteriorVelocity_via_fixed_components :
    Tendsto
      (fun epsilon : ℝ => posteriorVelocity Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
        (0 : ℝ × ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  let positiveLimit : ℝ := ∑' n : ℕ, oneCircleFullTubeCoefficient Real.pi
    (Real.sqrt (positiveCausticRadiusSq Real.pi n))
  let totalLimit : ℝ := fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos
  have htotal : 0 < (0 : ℝ) + positiveLimit + (totalLimit - positiveLimit) := by
    dsimp [positiveLimit, totalLimit]
    linarith [fullPhysicalIntegerPhaseTubeLimit_pi_pos_fixedPhysical]
  have hgate := tendsto_posteriorVelocity_of_scaled_preterminalPhysicalPart_limits
    (l := 𝓝[>] (0 : ℝ)) (z := (0 : ℝ × ℝ)) (c := fun epsilon : ℝ => epsilon ^ 2)
    (scale := fun epsilon : ℝ => epsilon)
    (regularVectorLimit := (0 : ℝ × ℝ))
    (causticVectorLimit := (0 : ℝ × ℝ))
    (exteriorVectorLimit := (0 : ℝ × ℝ))
    (regularScalarLimit := (0 : ℝ))
    (causticScalarLimit := positiveLimit)
    (exteriorScalarLimit := totalLimit - positiveLimit)
    Real.pi_pos
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hepsilon => sq_pos_of_pos hepsilon)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hepsilon => hepsilon)
    (by norm_num)
    (tendsto_epsilon_smul_midpoint_preterminalVectorPart_zero .regular)
    (tendsto_epsilon_smul_midpoint_preterminalVectorPart_zero .caustic)
    (tendsto_epsilon_smul_midpoint_preterminalVectorPart_zero .exterior)
    epsilon_mul_preterminalRegularScalarPart_tendsto_zero
    (by simpa [positiveLimit] using epsilon_mul_preterminalCausticScalarPart_tendsto)
    (by simpa [positiveLimit, totalLimit] using epsilon_mul_preterminalExteriorScalarPart_tendsto)
    htotal
  simpa [positiveLimit, totalLimit, branchVelocity] using hgate


end

end VPSP.RadialTwistPreterminalMidpointScalarComponents

#print axioms
  VPSP.RadialTwistPreterminalMidpointScalarComponents.eventually_midpointLowEnergyWidening_subset_caustic_union_exterior
#print axioms
  VPSP.RadialTwistPreterminalMidpointScalarComponents.epsilon_mul_preterminalRegularScalarPart_tendsto_zero
#print axioms
  VPSP.RadialTwistPreterminalMidpointScalarComponents.epsilon_mul_preterminalCausticScalarPart_tendsto
#print axioms
  VPSP.RadialTwistPreterminalMidpointScalarComponents.epsilon_mul_preterminalExteriorScalarPart_tendsto
#print axioms
  VPSP.RadialTwistPreterminalMidpointScalarComponents.tendsto_midpoint_posteriorVelocity_via_fixed_components
