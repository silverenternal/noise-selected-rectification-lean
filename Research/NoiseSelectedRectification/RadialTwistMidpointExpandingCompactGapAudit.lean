import Research.NoiseSelectedRectification.RadialTwistMidpointCausticTailSchedule

/-!
# Expanding-compact midpoint gap audit

The fixed compact noncaustic gap cannot be promoted verbatim to the
logarithmically expanding complement of the proof-selected caustic tubes.
The origin belongs to that complement, lies in every nonnegative radial ball,
and its actual OU-contracted midpoint centre is exactly zero.  Thus there is
no positive pointwise gap on the whole expanding complement.

This file also records a scale-correct repair.  At the true codimension-one
normalization, the denominator integrand is `epsilon⁻¹` times the ambient
`epsilon²`-rescaled kernel.  Widen the selected tube union by the finite-noise
energy sublevel

`‖G_epsilon(x)‖ < epsilon * sqrt (-log epsilon)`.

On the complement of this widening the Gaussian kernel is at most
`(2 / pi) * epsilon²`, so the codimension-one integrand and its set integral
are at most `(2 / pi) * epsilon`.  Intersecting with the prescribed ball
`radiusSquared x ≤ -4 log epsilon` and with the original selected-tube
complement only makes the set smaller.

The theorem deliberately does not claim that the added energy sublevel is
already covered by the fixed proof-selected widths.  Such a claim would need
quantitative lower control on those radius-dependent widths, whereas their
current specification proves only strict positivity one circle at a time.
-/

namespace VPSP.RadialTwistMidpointExpandingCompactGapAudit

open Filter Topology Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistMidpointNoncausticCompactGap
open VPSP.RadialTwistMidpointNoncausticCompactIntegral
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistMidpointCausticTailSchedule
open VPSP.RadialTwistMidpointCircleSeriesTannery
open VPSP.RadialTwistCausticRadiusSummability

noncomputable section

/-- The prescribed logarithmically expanding closed squared-radius ball. -/
def causticExpandingClosedBall (ε : ℝ) : Set (ℝ × ℝ) :=
  {x | radiusSquared x ≤ causticTailRadius ε}

theorem measurableSet_causticExpandingClosedBall (ε : ℝ) :
    MeasurableSet (causticExpandingClosedBall ε) := by
  exact measurableSet_le (by unfold radiusSquared; fun_prop) measurable_const

/-- The complement obtained by using only the existing proof-selected tubes
inside the prescribed expanding ball. -/
def originalExpandingTubeComplement
    (κ : ℝ) (hκ : 0 < κ) (ε : ℝ) : Set (ℝ × ℝ) :=
  causticExpandingClosedBall ε ∩
    physicalCausticSourceTubeComplement κ hκ

private theorem zero_not_mem_physicalIntegerCircleSourceTube
    {κ : ℝ} (hκ : 0 < κ) (n : ℤ) :
    (0 : ℝ × ℝ) ∉ physicalIntegerCircleSourceTube κ hκ n := by
  unfold physicalIntegerCircleSourceTube
  split_ifs with hR
  · intro hzero
    have hwidth := (physicalIntegerCircleTubeWidth_spec hκ n hR).2.1
    have hsqrt : 0 < Real.sqrt (integerCausticRadiusSq κ n) :=
      Real.sqrt_pos.2 hR
    change
      |Real.sqrt (radiusSquared (0 : ℝ × ℝ)) -
        Real.sqrt (integerCausticRadiusSq κ n)| <
          physicalIntegerCircleTubeWidth κ hκ n at hzero
    simp [radiusSquared] at hzero
    rw [abs_of_pos hsqrt] at hzero
    linarith
  · simp

/-- The origin is not captured by any strictly positive-radius selected
caustic tube. -/
theorem zero_mem_physicalCausticSourceTubeComplement
    {κ : ℝ} (hκ : 0 < κ) :
    (0 : ℝ × ℝ) ∈ physicalCausticSourceTubeComplement κ hκ := by
  unfold physicalCausticSourceTubeComplement
  refine ⟨mem_univ _, ?_⟩
  intro hmem
  rw [physicalCausticSourceTubeUnion, mem_iUnion] at hmem
  rcases hmem with ⟨n, hn⟩
  exact zero_not_mem_physicalIntegerCircleSourceTube hκ n hn

/-- Hence the origin belongs to the original expanding tube complement for
every physical refresh scale. -/
theorem zero_mem_originalExpandingTubeComplement
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (0 : ℝ × ℝ) ∈ originalExpandingTubeComplement κ hκ ε := by
  constructor
  · change radiusSquared (0 : ℝ × ℝ) ≤ causticTailRadius ε
    simpa [radiusSquared] using causticTailRadius_nonneg hε hε1
  · exact zero_mem_physicalCausticSourceTubeComplement hκ

theorem ouContractedInterpolation_midpoint_zero
    (κ ε : ℝ) :
    ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) = 0 := by
  simp [ouContractedInterpolation, affineRadialTwist, radialTwist, rotate,
    radiusSquared]

/-- Minimal counterexample to a positive expanding-compact gap: even the
actual finite-noise centre vanishes at a point of the original complement. -/
theorem no_pos_gap_on_originalExpandingTubeComplement
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ¬ ∃ m > 0, ∀ x ∈ originalExpandingTubeComplement κ hκ ε,
      m ≤ ‖ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x‖ := by
  rintro ⟨m, hm, hgap⟩
  have hzero := hgap 0
    (zero_mem_originalExpandingTubeComplement hκ hε hε1)
  rw [ouContractedInterpolation_midpoint_zero, norm_zero] at hzero
  linarith

/-- Energy width that compensates exactly for the `epsilon⁻¹` loss of the
codimension-one normalization. -/
def causticEnergyWideningWidth (ε : ℝ) : ℝ :=
  ε * Real.sqrt (-Real.log ε)

theorem causticEnergyWideningWidth_pos
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    0 < causticEnergyWideningWidth ε := by
  unfold causticEnergyWideningWidth
  exact mul_pos hε (Real.sqrt_pos.2 (neg_pos.mpr (Real.log_neg hε hε1)))

/-- Finite-noise low-energy neighbourhood of all caustics, including the
origin.  It is the extra widening missing from the fixed selected tubes. -/
def midpointLowEnergyWidening (κ ε : ℝ) : Set (ℝ × ℝ) :=
  {x | ‖ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x‖ <
    causticEnergyWideningWidth ε}

/-- Unlike the original selected tubes, the energy widening captures the
zero-centre origin at every genuinely small refresh scale. -/
theorem zero_mem_midpointLowEnergyWidening
    (κ : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (0 : ℝ × ℝ) ∈ midpointLowEnergyWidening κ ε := by
  change ‖ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ)
      (0 : ℝ × ℝ)‖ < causticEnergyWideningWidth ε
  rw [ouContractedInterpolation_midpoint_zero, norm_zero]
  exact causticEnergyWideningWidth_pos hε hε1

theorem measurableSet_midpointLowEnergyWidening (κ ε : ℝ) :
    MeasurableSet (midpointLowEnergyWidening κ ε) := by
  exact measurableSet_lt
    ((continuous_ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ)).norm.measurable)
    measurable_const

/-- The proof-selected tube union widened by the scale-correct low-energy
sublevel. -/
def energyWidenedPhysicalCausticTubeUnion
    (κ : ℝ) (hκ : 0 < κ) (ε : ℝ) : Set (ℝ × ℝ) :=
  physicalCausticSourceTubeUnion κ hκ ∪ midpointLowEnergyWidening κ ε

/-- Region retained after the widening, additionally restricted to the exact
`R(epsilon) = -4 log epsilon` expanding ball. -/
def expandingEnergySeparatedTubeComplement
    (κ : ℝ) (hκ : 0 < κ) (ε : ℝ) : Set (ℝ × ℝ) :=
  causticExpandingClosedBall ε ∩
    (energyWidenedPhysicalCausticTubeUnion κ hκ ε)ᶜ

theorem measurableSet_expandingEnergySeparatedTubeComplement
    {κ ε : ℝ} (hκ : 0 < κ) :
    MeasurableSet (expandingEnergySeparatedTubeComplement κ hκ ε) := by
  exact (measurableSet_causticExpandingClosedBall ε).inter
    ((measurableSet_physicalCausticSourceTubeUnion hκ).union
      (measurableSet_midpointLowEnergyWidening κ ε)).compl

theorem expandingEnergySeparatedTubeComplement_subset_original
    {κ ε : ℝ} (hκ : 0 < κ) :
    expandingEnergySeparatedTubeComplement κ hκ ε ⊆
      originalExpandingTubeComplement κ hκ ε := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  unfold physicalCausticSourceTubeComplement
  exact ⟨mem_univ x, fun htube => hx.2 (mem_union_left _ htube)⟩

/-- Outside the energy widening, the actual finite-noise midpoint centre has
the scheduled `epsilon * sqrt (-log epsilon)` lower bound. -/
theorem causticEnergyWideningWidth_le_norm_of_mem
    {κ ε : ℝ} {hκ : 0 < κ} {x : ℝ × ℝ}
    (hx : x ∈ expandingEnergySeparatedTubeComplement κ hκ ε) :
    causticEnergyWideningWidth ε ≤
      ‖ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x‖ := by
  exact le_of_not_gt (fun hlt => hx.2 (mem_union_right _ hlt))

/-- The scheduled energy separation leaves at most `epsilon²` of the ambient
two-dimensional kernel height. -/
theorem rescaledContractedMidpointKernel_le_epsilon_sq_of_energySeparated
    {κ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ × ℝ}
    (hsep : causticEnergyWideningWidth ε ≤
      ‖ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x‖) :
    rescaledContractedMidpointKernel κ ε x ≤
      (2 / Real.pi) * ε ^ 2 := by
  let L : ℝ := -Real.log ε
  have hL : 0 ≤ L := by
    dsimp [L]
    exact neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
  let m : ℝ := 2 * ε * Real.sqrt L
  have hm : 0 ≤ m := by
    dsimp [m]
    positivity
  have hgap : m / 2 ≤
      ‖ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x‖ := by
    calc
      m / 2 = causticEnergyWideningWidth ε := by
        dsimp [m, L, causticEnergyWideningWidth]
        ring
      _ ≤ ‖ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x‖ := hsep
  have hkernel := rescaledContractedMidpointKernel_le_of_half_gap
    hε hm hgap
  have hexponent : -(m ^ 2) / (2 * ε ^ 2) = 2 * Real.log ε := by
    have hsqrt : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL
    dsimp [m, L] at hsqrt ⊢
    field_simp [ne_of_gt hε]
    nlinarith
  calc
    rescaledContractedMidpointKernel κ ε x ≤
        (2 / Real.pi) * Real.exp (-(m ^ 2) / (2 * ε ^ 2)) := hkernel
    _ = (2 / Real.pi) * ε ^ 2 := by
      rw [hexponent]
      rw [show Real.exp (2 * Real.log ε) =
          Real.exp (Real.log ε) ^ 2 by
        exact Real.exp_nat_mul (Real.log ε) 2]
      rw [Real.exp_log hε]

/-- After converting to the true codimension-one normalization, the retained
pointwise likelihood is `O(epsilon)`. -/
theorem midpointRescaledDenominatorIntegrand_le_epsilon_of_energySeparated
    {κ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ × ℝ}
    (hsep : causticEnergyWideningWidth ε ≤
      ‖ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x‖) :
    midpointRescaledDenominatorIntegrand κ ε x ≤
      (2 / Real.pi) * ε := by
  rw [midpointRescaledDenominatorIntegrand_eq_inv_mul hε]
  have hkernel :=
    rescaledContractedMidpointKernel_le_epsilon_sq_of_energySeparated
      hε hε1 hsep
  calc
    ε⁻¹ * rescaledContractedMidpointKernel κ ε x ≤
        ε⁻¹ * ((2 / Real.pi) * ε ^ 2) :=
      mul_le_mul_of_nonneg_left hkernel (inv_nonneg.mpr hε.le)
    _ = (2 / Real.pi) * ε := by
      field_simp [ne_of_gt hε]

/-- Main scale-correct expanding-complement estimate.  The exact expanding
ball and the proof-selected tubes occur in the set definition, while the
additional energy widening supplies the lower bound that the original
complement cannot have. -/
theorem setIntegral_expandingEnergySeparatedTubeComplement_le
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ x in expandingEnergySeparatedTubeComplement κ hκ ε,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) ≤
      (2 / Real.pi) * ε := by
  let S := expandingEnergySeparatedTubeComplement κ hκ ε
  let C := (2 / Real.pi) * ε
  have hS : MeasurableSet S :=
    measurableSet_expandingEnergySeparatedTubeComplement hκ
  have hInt := integrable_midpointRescaledDenominatorIntegrand (κ := κ) hε
  have hmono :
      (∫ x in S, midpointRescaledDenominatorIntegrand κ ε x
          ∂standardGaussianMeasure) ≤
        ∫ _x in S, C ∂standardGaussianMeasure := by
    apply setIntegral_mono_on hInt.integrableOn integrableOn_const hS
    intro x hx
    exact midpointRescaledDenominatorIntegrand_le_epsilon_of_energySeparated
      hε hε1 (causticEnergyWideningWidth_le_norm_of_mem hx)
  have hmassENN : standardGaussianMeasure S ≤ 1 := by
    calc
      standardGaussianMeasure S ≤ standardGaussianMeasure Set.univ :=
        measure_mono (subset_univ S)
      _ = 1 := measure_univ
  have hmass : (standardGaussianMeasure S).toReal ≤ 1 := by
    have hreal := ENNReal.toReal_mono
      (show (1 : ENNReal) ≠ ⊤ by simp) hmassENN
    simpa using hreal
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  calc
    (∫ x in S, midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) ≤
        ∫ _x in S, C ∂standardGaussianMeasure := hmono
    _ = C * (standardGaussianMeasure S).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hmass hC
    _ = (2 / Real.pi) * ε := by simp [C]

/-- Consequently the genuinely codimension-one normalized integral on the
scale-correct widened complement tends to zero. -/
theorem expandingEnergySeparatedTubeComplement_tendsto_zero
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto
      (fun ε : ℝ =>
        ∫ x in expandingEnergySeparatedTubeComplement κ hκ ε,
          midpointRescaledDenominatorIntegrand κ ε x
          ∂standardGaussianMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ∫ x in expandingEnergySeparatedTubeComplement κ hκ ε,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun x => by
      unfold midpointRescaledDenominatorIntegrand
      exact mul_nonneg hε.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hε) (by norm_num)) _ _)
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ x in expandingEnergySeparatedTubeComplement κ hκ ε,
          midpointRescaledDenominatorIntegrand κ ε x
          ∂standardGaussianMeasure) ≤ (2 / Real.pi) * ε := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with ε hε
    exact setIntegral_expandingEnergySeparatedTubeComplement_le
      hκ hε.1 hε.2
  have hlim : Tendsto (fun ε : ℝ => (2 / Real.pi) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
  exact squeeze_zero' hnonneg hupper hlim

end

end VPSP.RadialTwistMidpointExpandingCompactGapAudit

#print axioms VPSP.RadialTwistMidpointExpandingCompactGapAudit.no_pos_gap_on_originalExpandingTubeComplement
#print axioms VPSP.RadialTwistMidpointExpandingCompactGapAudit.setIntegral_expandingEnergySeparatedTubeComplement_le
#print axioms VPSP.RadialTwistMidpointExpandingCompactGapAudit.expandingEnergySeparatedTubeComplement_tendsto_zero
