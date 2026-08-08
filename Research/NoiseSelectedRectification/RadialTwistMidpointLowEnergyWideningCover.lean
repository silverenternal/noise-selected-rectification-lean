import Research.NoiseSelectedRectification.RadialTwistMidpointExpandingCompactGapAudit
import Research.NoiseSelectedRectification.RadialTwistBalancedPhaseCovering

/-!
# Phase-uniform cover of the midpoint low-energy widening

The expanding-compact gap audit introduced the finite-noise sublevel

`||G_epsilon(x)|| < epsilon * sqrt (-log epsilon)`.

It cannot be absorbed into the previously proof-selected caustic tubes by
assuming a uniform lower bound for their widths: no such bound is available.
This file instead gives an explicit epsilon-dependent family at the main
twist strength `kappa = pi`.

The first positive squared caustic radius is `1`, and every subsequent
integer phase is separated from it by the exact squared-radius spacing `2`.
We use the common squared-radius width

`W(epsilon) = 6 * epsilon * sqrt (-log epsilon)`.

For `W <= 1/2`, the region `R < 1-W` is the regular origin branch and the
closed tubes `|R-R_n| <= W` cover every other low-energy point.  The proof is
uniform over all integer phases: outside every tube, the global phase-covering
theorem gives `6w <= |cos(theta/2)|`, while the exact contracted half-angle
energy and `||G|| < w` give the incompatible strict upper bound.

The explicit family is deliberately wider than the low-energy sublevel.  Its
added halo lies outside that sublevel, so the scale-correct kernel estimate
from the gap audit bounds its complete `epsilon D` contribution by
`(2/pi) * epsilon`.  Thus the halo tends to zero without any assertion about
the proof-selected radius-dependent widths.
-/

namespace VPSP.RadialTwistMidpointLowEnergyWideningCover

open Filter Topology Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistMidpointCausticTailSchedule
open VPSP.RadialTwistMidpointExpandingCompactGapAudit
open VPSP.RadialTwistMidpointNoncausticCompactIntegral
open VPSP.RadialTwistBalancedPhaseGeometry
open VPSP.RadialTwistBalancedPhaseCovering
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistCausticTubeDisjointness
open VPSP.RadialTwistCausticLaw
open VPSP.PlanarEnergyNormBridge

noncomputable section

/-- Short name for the energy scale introduced by the gap audit. -/
def midpointLowEnergyScale (ε : ℝ) : ℝ :=
  causticEnergyWideningWidth ε

/-- Explicit common squared-radius width for every integer caustic phase. -/
def midpointAdaptiveSquaredRadiusWidth (ε : ℝ) : ℝ :=
  6 * midpointLowEnergyScale ε

/-- The epsilon-dependent regular branch about the origin.  Its upper
boundary is exactly the lower boundary of the first physical adaptive tube. -/
def midpointAdaptiveOriginBranch (ε : ℝ) : Set (ℝ × ℝ) :=
  {x | radiusSquared x < 1 - midpointAdaptiveSquaredRadiusWidth ε}

/-- Closed adaptive tube around one integer odd phase.  Quantifying over all
integers is intentional: it makes the phase covering genuinely uniform. -/
def midpointAdaptiveIntegerPhaseTube (ε : ℝ) (n : ℤ) : Set (ℝ × ℝ) :=
  {x | radiusSquared x ∈ integerCausticRadiusTube Real.pi
    (midpointAdaptiveSquaredRadiusWidth ε) n}

/-- Union of the complete all-integer adaptive caustic family. -/
def midpointAdaptiveCausticTubeUnion (ε : ℝ) : Set (ℝ × ℝ) :=
  ⋃ n : ℤ, midpointAdaptiveIntegerPhaseTube ε n

/-- Origin regular branch plus the complete adaptive caustic family. -/
def midpointAdaptiveLowEnergyCover (ε : ℝ) : Set (ℝ × ℝ) :=
  midpointAdaptiveOriginBranch ε ∪ midpointAdaptiveCausticTubeUnion ε

/-- The part added when the explicit origin/tube cover is compared with the
actual low-energy sublevel. -/
def midpointAdaptiveAddedHalo (ε : ℝ) : Set (ℝ × ℝ) :=
  midpointAdaptiveLowEnergyCover ε \ midpointLowEnergyWidening Real.pi ε

/-- Closed squared-radius ball used to quantify the shrinking regular-origin
microbranch. -/
def midpointClosedRadialBall (A : ℝ) : Set (ℝ × ℝ) :=
  {x | radiusSquared x ≤ A}

/-- Actual epsilon-D contribution of the adaptive origin branch. -/
def midpointAdaptiveOriginContribution (ε : ℝ) : ℝ :=
  ∫ x in midpointAdaptiveOriginBranch ε,
    midpointRescaledDenominatorIntegrand Real.pi ε x
    ∂standardGaussianMeasure

theorem midpointLowEnergyScale_pos
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    0 < midpointLowEnergyScale ε := by
  exact causticEnergyWideningWidth_pos hε hε1

theorem midpointAdaptiveSquaredRadiusWidth_nonneg
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    0 ≤ midpointAdaptiveSquaredRadiusWidth ε := by
  exact (mul_pos (by norm_num) (midpointLowEnergyScale_pos hε hε1)).le

theorem measurableSet_midpointAdaptiveOriginBranch (ε : ℝ) :
    MeasurableSet (midpointAdaptiveOriginBranch ε) := by
  exact measurableSet_lt (by unfold radiusSquared; fun_prop) measurable_const

theorem measurableSet_midpointAdaptiveIntegerPhaseTube (ε : ℝ) (n : ℤ) :
    MeasurableSet (midpointAdaptiveIntegerPhaseTube ε n) := by
  exact (measurableSet_Icc.preimage (by unfold radiusSquared; fun_prop))

theorem measurableSet_midpointAdaptiveCausticTubeUnion (ε : ℝ) :
    MeasurableSet (midpointAdaptiveCausticTubeUnion ε) := by
  exact MeasurableSet.iUnion
    (fun n => measurableSet_midpointAdaptiveIntegerPhaseTube ε n)

theorem measurableSet_midpointAdaptiveLowEnergyCover (ε : ℝ) :
    MeasurableSet (midpointAdaptiveLowEnergyCover ε) :=
  (measurableSet_midpointAdaptiveOriginBranch ε).union
    (measurableSet_midpointAdaptiveCausticTubeUnion ε)

theorem measurableSet_midpointAdaptiveAddedHalo (ε : ℝ) :
    MeasurableSet (midpointAdaptiveAddedHalo ε) :=
  (measurableSet_midpointAdaptiveLowEnergyCover ε).diff
    (measurableSet_midpointLowEnergyWidening Real.pi ε)

theorem measurableSet_midpointClosedRadialBall (A : ℝ) :
    MeasurableSet (midpointClosedRadialBall A) := by
  exact measurableSet_le (by unfold radiusSquared; fun_prop) measurable_const

private theorem integerCausticRadiusSq_pi (n : ℤ) :
    integerCausticRadiusSq Real.pi n = 5 + 2 * (n : ℝ) := by
  unfold integerCausticRadiusSq
  field_simp [Real.pi_ne_zero]
  ring

/-- The first physical integer phase at `kappa=pi` has squared radius one. -/
theorem integerCausticRadiusSq_pi_neg_two :
    integerCausticRadiusSq Real.pi (-2) = 1 := by
  rw [integerCausticRadiusSq_pi]
  norm_num

/-- The origin branch and every adaptive integer tube are disjoint while the
common width is below one.  For nonphysical phases the tube cannot reach a
nonnegative squared radius; the first physical tube starts exactly at the
origin-branch boundary. -/
theorem disjoint_midpointAdaptiveOriginBranch_integerPhaseTube
    {ε : ℝ} (hW : midpointAdaptiveSquaredRadiusWidth ε < 1) (n : ℤ) :
    Disjoint (midpointAdaptiveOriginBranch ε)
      (midpointAdaptiveIntegerPhaseTube ε n) := by
  rw [Set.disjoint_left]
  intro x hxOrigin hxTube
  change radiusSquared x < 1 - midpointAdaptiveSquaredRadiusWidth ε at hxOrigin
  change radiusSquared x ∈
    integerCausticRadiusTube Real.pi
      (midpointAdaptiveSquaredRadiusWidth ε) n at hxTube
  rw [integerCausticRadiusTube, mem_Icc, integerCausticRadiusSq_pi] at hxTube
  have hR0 : 0 ≤ radiusSquared x := by
    unfold radiusSquared
    positivity
  by_cases hn : n ≤ -3
  · have hnReal : (n : ℝ) ≤ -3 := by exact_mod_cast hn
    have hupper : 5 + 2 * (n : ℝ) +
        midpointAdaptiveSquaredRadiusWidth ε < 0 := by
      linarith
    linarith [hxTube.2]
  · have hnLower : (-2 : ℤ) ≤ n := by omega
    have hnReal : (-2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnLower
    linarith [hxTube.1]

/-- Closed adaptive tubes are pairwise disjoint at the explicit half-spacing
threshold.  This uses the exact all-integer phase spacing, not selected
one-circle widths. -/
theorem disjoint_midpointAdaptiveIntegerPhaseTube
    {ε : ℝ} (hW : midpointAdaptiveSquaredRadiusWidth ε < 1)
    {m n : ℤ} (hmn : m ≠ n) :
    Disjoint (midpointAdaptiveIntegerPhaseTube ε m)
      (midpointAdaptiveIntegerPhaseTube ε n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  change radiusSquared x ∈
    integerCausticRadiusTube Real.pi
      (midpointAdaptiveSquaredRadiusWidth ε) m at hxm
  change radiusSquared x ∈
    integerCausticRadiusTube Real.pi
      (midpointAdaptiveSquaredRadiusWidth ε) n at hxn
  rw [integerCausticRadiusTube, mem_Icc] at hxm hxn
  have hsep := abs_integerCausticRadiusSq_sub_ge Real.pi_pos hmn
  have hnear :
      |integerCausticRadiusSq Real.pi n -
          integerCausticRadiusSq Real.pi m| ≤
        2 * midpointAdaptiveSquaredRadiusWidth ε := by
    rw [abs_le]
    constructor <;> linarith
  have hspacing : 2 * Real.pi / Real.pi = 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hspacing] at hsep
  linarith

private theorem lowEnergy_radius_upper
    {ε : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ midpointLowEnergyWidening Real.pi ε) :
    radiusSquared
        (ouContractedInterpolation Real.pi (ε ^ 2) (1 / 2 : ℝ) x) <
      2 * midpointLowEnergyScale ε ^ 2 := by
  have hnorm := hx
  change ‖ouContractedInterpolation Real.pi (ε ^ 2) (1 / 2 : ℝ) x‖ <
    midpointLowEnergyScale ε at hnorm
  have hbridge := radiusSquared_le_two_productNormSq
    (ouContractedInterpolation Real.pi (ε ^ 2) (1 / 2 : ℝ) x)
  have hscale0 : 0 ≤ midpointLowEnergyScale ε :=
    le_of_lt (lt_of_le_of_lt (norm_nonneg _) hnorm)
  have hnorm0 := norm_nonneg
    (ouContractedInterpolation Real.pi (ε ^ 2) (1 / 2 : ℝ) x)
  have hsq :
      ‖ouContractedInterpolation Real.pi (ε ^ 2) (1 / 2 : ℝ) x‖ ^ 2 <
        midpointLowEnergyScale ε ^ 2 := by
    nlinarith
  exact hbridge.trans_lt (by nlinarith)

theorem disjoint_midpointAdaptiveOriginBranch_causticTubeUnion
    {ε : ℝ} (hW : midpointAdaptiveSquaredRadiusWidth ε < 1) :
    Disjoint (midpointAdaptiveOriginBranch ε)
      (midpointAdaptiveCausticTubeUnion ε) := by
  rw [Set.disjoint_left]
  intro x hxOrigin hxUnion
  rw [midpointAdaptiveCausticTubeUnion, mem_iUnion] at hxUnion
  rcases hxUnion with ⟨n, hxn⟩
  exact Set.disjoint_left.mp
    (disjoint_midpointAdaptiveOriginBranch_integerPhaseTube hW n)
      hxOrigin hxn

private theorem midpointLowEnergy_mem_adaptiveTubeUnion_of_radius_ge_half
    {ε : ℝ} (hε : 0 < ε) (hεHalf : ε ≤ 1 / 2)
    (hscale : midpointLowEnergyScale ε ≤ 1 / 12)
    {x : ℝ × ℝ} (hxLow : x ∈ midpointLowEnergyWidening Real.pi ε)
    (hRHalf : 1 / 2 ≤ radiusSquared x) :
    x ∈ midpointAdaptiveCausticTubeUnion ε := by
  have hε1 : ε < 1 := lt_of_le_of_lt hεHalf (by norm_num)
  let w := midpointLowEnergyScale ε
  let W := midpointAdaptiveSquaredRadiusWidth ε
  have hw0 : 0 < w := midpointLowEnergyScale_pos hε hε1
  have hWdef : W = 6 * w := rfl
  have hW0 : 0 ≤ W := by rw [hWdef]; positivity
  have hWHalf : W ≤ 1 / 2 := by
    dsimp [W, midpointAdaptiveSquaredRadiusWidth, w]
    nlinarith
  have hWOne : W < 1 := lt_of_le_of_lt hWHalf (by norm_num)
  by_contra hxUnion
  have hout : ∀ n : ℤ,
      radiusSquared x ∉ integerCausticRadiusTube Real.pi W n := by
    intro n hn
    apply hxUnion
    rw [midpointAdaptiveCausticTubeUnion, mem_iUnion]
    exact ⟨n, hn⟩
  have hwidthPhase : Real.pi * W ≤ Real.pi := by
    simpa using mul_le_mul_of_nonneg_left hWOne.le Real.pi_pos.le
  have hgood : goodHalfAnglePhase Real.pi
      (Real.sin (Real.pi * W / 2)) x :=
    goodHalfAnglePhase_of_not_mem_integerCausticRadiusTube
      Real.pi_pos hW0 hwidthPhase hout
  have hangle0 : 0 ≤ Real.pi * W / 2 := by positivity
  have hangleHalf : Real.pi * W / 2 ≤ Real.pi / 2 := by
    exact div_le_div_of_nonneg_right hwidthPhase (by norm_num)
  have hsinLower := Real.mul_le_sin hangle0 hangleHalf
  have hsigmaLower : 6 * w ≤ Real.sin (Real.pi * W / 2) := by
    calc
      6 * w = (2 / Real.pi) * (Real.pi * W / 2) := by
        rw [hWdef]
        field_simp [Real.pi_ne_zero]
      _ ≤ Real.sin (Real.pi * W / 2) := hsinLower
  have hsigma0 : 0 ≤ Real.sin (Real.pi * W / 2) :=
    (mul_nonneg (by norm_num) hw0.le).trans hsigmaLower
  have henergy := goodHalfAnglePhase_energy_lower
    (κ := Real.pi) (c := ε ^ 2) (t := (1 / 2 : ℝ))
    (sigma := Real.sin (Real.pi * W / 2))
    (by nlinarith [sq_nonneg ε]) (by norm_num) (by norm_num)
    hsigma0 hgood
  have hsqrtLower : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ε ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ε]
  have hcoefficient : (1 / 2 : ℝ) ≤
      4 * contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) *
        (1 / 2 : ℝ) := by
    convert hsqrtLower using 1
    simp [contractedIdentityCoefficient, ouRetainedScale]
    ring
  have hphaseSq : (6 * w) ^ 2 ≤
      Real.sin (Real.pi * W / 2) ^ 2 := by
    exact (sq_le_sq₀ (by positivity) hsigma0).2 hsigmaLower
  have hlower : 9 * w ^ 2 ≤
      4 * contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) *
          (1 / 2 : ℝ) *
          Real.sin (Real.pi * W / 2) ^ 2 * radiusSquared x := by
    calc
      9 * w ^ 2 =
          (1 / 2 : ℝ) * (6 * w) ^ 2 * (1 / 2 : ℝ) := by ring
      _ ≤
          (4 * contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) *
            (1 / 2 : ℝ)) *
            Real.sin (Real.pi * W / 2) ^ 2 * radiusSquared x := by
        gcongr
      _ = _ := by ring
  have hupper := lowEnergy_radius_upper hxLow
  change radiusSquared
      (ouContractedInterpolation Real.pi (ε ^ 2) (1 / 2 : ℝ) x) <
    2 * w ^ 2 at hupper
  have := hlower.trans henergy
  nlinarith

/-- Main phase-uniform geometric theorem.  No lower bound for the
proof-selected `delta_n` occurs.  The conclusion is an actual inclusion,
deduced from the exact contracted half-angle energy and the global integer
phase covering. -/
theorem midpointLowEnergyWidening_subset_adaptive_cover
    {ε : ℝ} (hε : 0 < ε) (hεHalf : ε ≤ 1 / 2)
    (hscale : midpointLowEnergyScale ε ≤ 1 / 12) :
    midpointLowEnergyWidening Real.pi ε ⊆
      midpointAdaptiveLowEnergyCover ε := by
  intro x hxLow
  by_cases hxOrigin : x ∈ midpointAdaptiveOriginBranch ε
  · exact mem_union_left _ hxOrigin
  · apply mem_union_right
    apply midpointLowEnergy_mem_adaptiveTubeUnion_of_radius_ge_half
      hε hεHalf hscale hxLow
    have hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2 := by
      unfold midpointAdaptiveSquaredRadiusWidth
      nlinarith
    change ¬ radiusSquared x < 1 - midpointAdaptiveSquaredRadiusWidth ε at hxOrigin
    linarith

private theorem radius_lt_half_outside_fixed_integer_tubes
    {x : ℝ × ℝ} (hx : radiusSquared x < 1 / 2) :
    ∀ n : ℤ,
      radiusSquared x ∉ integerCausticRadiusTube Real.pi (1 / 2) n := by
  intro n hn
  rw [integerCausticRadiusTube, mem_Icc, integerCausticRadiusSq_pi] at hn
  have hR0 : 0 ≤ radiusSquared x := by
    unfold radiusSquared
    positivity
  by_cases hneg : n ≤ -3
  · have hnReal : (n : ℝ) ≤ -3 := by exact_mod_cast hneg
    linarith [hn.2]
  · have hnLower : (-2 : ℤ) ≤ n := by omega
    have hnReal : (-2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnLower
    linarith [hn.1]

/-- On the fixed regular core below the first half-spacing, low contracted
energy forces the source into an `O(w^2)` squared-radius microball. -/
theorem radiusSquared_lt_sixteen_scale_sq_of_lowEnergy_of_lt_half
    {ε : ℝ} (hε : 0 < ε) (hεHalf : ε ≤ 1 / 2)
    {x : ℝ × ℝ} (hxLow : x ∈ midpointLowEnergyWidening Real.pi ε)
    (hxHalf : radiusSquared x < 1 / 2) :
    radiusSquared x < 16 * midpointLowEnergyScale ε ^ 2 := by
  let w := midpointLowEnergyScale ε
  have hε1 : ε < 1 := lt_of_le_of_lt hεHalf (by norm_num)
  have hw0 : 0 < w := midpointLowEnergyScale_pos hε hε1
  have hout := radius_lt_half_outside_fixed_integer_tubes hxHalf
  have hgood : goodHalfAnglePhase Real.pi
      (Real.sin (Real.pi * (1 / 2 : ℝ) / 2)) x :=
    goodHalfAnglePhase_of_not_mem_integerCausticRadiusTube
      Real.pi_pos (by norm_num)
      (by nlinarith [Real.pi_pos]) hout
  have hsinLower : (1 / 2 : ℝ) ≤
      Real.sin (Real.pi * (1 / 2 : ℝ) / 2) := by
    have h := Real.mul_le_sin
      (x := Real.pi * (1 / 2 : ℝ) / 2)
      (by positivity) (by nlinarith [Real.pi_pos])
    convert h using 1
    field_simp [Real.pi_ne_zero]
  have hsigma0 : 0 ≤ Real.sin (Real.pi * (1 / 2 : ℝ) / 2) :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hsinLower
  have henergy := goodHalfAnglePhase_energy_lower
    (κ := Real.pi) (c := ε ^ 2) (t := (1 / 2 : ℝ))
    (sigma := Real.sin (Real.pi * (1 / 2 : ℝ) / 2))
    (by nlinarith [sq_nonneg ε]) (by norm_num) (by norm_num)
    hsigma0 hgood
  have hsqrtLower : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ε ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ε]
  have hcoefficient : (1 / 2 : ℝ) ≤
      4 * contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) *
        (1 / 2 : ℝ) := by
    convert hsqrtLower using 1
    simp [contractedIdentityCoefficient, ouRetainedScale]
    ring
  have hphaseSq : (1 / 2 : ℝ) ^ 2 ≤
      Real.sin (Real.pi * (1 / 2 : ℝ) / 2) ^ 2 :=
    (sq_le_sq₀ (by norm_num) hsigma0).2 hsinLower
  have hlower : radiusSquared x / 8 ≤
      4 * contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) *
          (1 / 2 : ℝ) *
          Real.sin (Real.pi * (1 / 2 : ℝ) / 2) ^ 2 * radiusSquared x := by
    have hR0 : 0 ≤ radiusSquared x := by
      unfold radiusSquared
      positivity
    calc
      radiusSquared x / 8 =
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * radiusSquared x := by ring
      _ ≤ _ := by gcongr
  have hupper := lowEnergy_radius_upper hxLow
  change radiusSquared
      (ouContractedInterpolation Real.pi (ε ^ 2) (1 / 2 : ℝ) x) <
    2 * w ^ 2 at hupper
  have := hlower.trans henergy
  nlinarith

/-- The low-energy part of the adaptive origin branch lies in the shrinking
regular microball.  The caustic collar has already been routed to the first
adaptive tube by the all-integer phase theorem. -/
theorem adaptiveOrigin_inter_lowEnergy_subset_microball
    {ε : ℝ} (hε : 0 < ε) (hεHalf : ε ≤ 1 / 2)
    (hscale : midpointLowEnergyScale ε ≤ 1 / 12) :
    midpointAdaptiveOriginBranch ε ∩
        midpointLowEnergyWidening Real.pi ε ⊆
      midpointClosedRadialBall (16 * midpointLowEnergyScale ε ^ 2) := by
  intro x hx
  have hW : midpointAdaptiveSquaredRadiusWidth ε < 1 := by
    unfold midpointAdaptiveSquaredRadiusWidth
    nlinarith
  have hxHalf : radiusSquared x < 1 / 2 := by
    by_contra hnot
    have htube := midpointLowEnergy_mem_adaptiveTubeUnion_of_radius_ge_half
      hε hεHalf hscale hx.2 (le_of_not_gt hnot)
    exact Set.disjoint_left.mp
      (disjoint_midpointAdaptiveOriginBranch_causticTubeUnion hW)
        hx.1 htube
  exact (radiusSquared_lt_sixteen_scale_sq_of_lowEnergy_of_lt_half
    hε hεHalf hx.2 hxHalf).le

/-- Exact small-ball estimate under the planar standard Gaussian. -/
theorem standardGaussianMeasure_midpointClosedRadialBall_toReal_le
    {A : ℝ} (hA : 0 ≤ A) :
    (standardGaussianMeasure (midpointClosedRadialBall A)).toReal ≤ A / 2 := by
  have hset : midpointClosedRadialBall A = (openRadialTail A)ᶜ := by
    ext x
    simp [midpointClosedRadialBall, openRadialTail]
  have htail : standardGaussianMeasure (openRadialTail A) =
      ENNReal.ofReal (Real.exp (-A / 2)) :=
    standardGaussianMeasure_openRadialTail A hA
  have htailFinite : standardGaussianMeasure (openRadialTail A) ≠ ⊤ := by
    rw [htail]
    simp
  have hmeasure : standardGaussianMeasure (midpointClosedRadialBall A) =
      1 - ENNReal.ofReal (Real.exp (-A / 2)) := by
    rw [hset, MeasureTheory.measure_compl
      (measurableSet_openRadialTail A) htailFinite]
    rw [measure_univ, htail]
  have hexp0 : 0 ≤ Real.exp (-A / 2) := Real.exp_nonneg _
  have hexp1 : Real.exp (-A / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  rw [hmeasure, ENNReal.toReal_sub_of_le]
  · rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hexp0]
    have h := Real.add_one_le_exp (-A / 2)
    linarith
  · simpa using ENNReal.ofReal_le_ofReal hexp1
  · simp

private theorem midpointRescaledDenominatorIntegrand_nonneg
    {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    0 ≤ midpointRescaledDenominatorIntegrand Real.pi ε x := by
  unfold midpointRescaledDenominatorIntegrand
  exact mul_nonneg hε.le
    (additiveGaussianKernelReal_nonneg
      (ouPosteriorVariance_pos (sq_pos_of_pos hε) (by norm_num)) _ _)

private theorem setIntegral_energySeparated_le
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hsep : ∀ x ∈ S, midpointLowEnergyScale ε ≤
      ‖ouContractedInterpolation Real.pi (ε ^ 2) (1 / 2 : ℝ) x‖) :
    (∫ x in S, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤
      (2 / Real.pi) * ε := by
  let C := (2 / Real.pi) * ε
  have hInt := integrable_midpointRescaledDenominatorIntegrand
    (κ := Real.pi) hε
  have hmono :
      (∫ x in S, midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure) ≤
        ∫ _x in S, C ∂standardGaussianMeasure := by
    apply setIntegral_mono_on hInt.integrableOn integrableOn_const hS
    intro x hx
    exact midpointRescaledDenominatorIntegrand_le_epsilon_of_energySeparated
      hε hε1 (hsep x hx)
  have hmassENN : standardGaussianMeasure S ≤ 1 := by
    calc
      standardGaussianMeasure S ≤ standardGaussianMeasure Set.univ :=
        measure_mono (subset_univ S)
      _ = 1 := measure_univ
  have hmass : (standardGaussianMeasure S).toReal ≤ 1 := by
    have hreal := ENNReal.toReal_mono
      (show (1 : ENNReal) ≠ ⊤ by simp) hmassENN
    simpa using hreal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    (∫ x in S, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤
        ∫ _x in S, C ∂standardGaussianMeasure := hmono
    _ = C * (standardGaussianMeasure S).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hmass hC
    _ = (2 / Real.pi) * ε := by simp [C]

/-- Quantitative regular-microbranch bound.  Its rate is
`epsilon * (-log epsilon)`, hence it vanishes despite the `epsilon⁻¹`
codimension-one normalization. -/
theorem setIntegral_midpoint_regular_microball_le
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ x in midpointClosedRadialBall
          (16 * midpointLowEnergyScale ε ^ 2),
        midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤
      (16 / Real.pi) * (-ε * Real.log ε) := by
  let A := 16 * midpointLowEnergyScale ε ^ 2
  let C := ε⁻¹ * (2 / Real.pi)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : MeasurableSet (midpointClosedRadialBall A) :=
    measurableSet_midpointClosedRadialBall A
  have hInt := integrable_midpointRescaledDenominatorIntegrand
    (κ := Real.pi) hε
  have hmono :
      (∫ x in midpointClosedRadialBall A,
          midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure) ≤
        ∫ _x in midpointClosedRadialBall A, C
          ∂standardGaussianMeasure := by
    apply setIntegral_mono_on hInt.integrableOn integrableOn_const hS
    intro x _hx
    rw [midpointRescaledDenominatorIntegrand_eq_inv_mul hε]
    exact mul_le_mul_of_nonneg_left
      (rescaledContractedMidpointKernel_le_two_div_pi
        (ne_of_gt hε) Real.pi x)
      (inv_nonneg.mpr hε.le)
  have hmass :=
    standardGaussianMeasure_midpointClosedRadialBall_toReal_le hA
  have hlog : 0 ≤ -Real.log ε :=
    neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
  have hsqrtSq : Real.sqrt (-Real.log ε) ^ 2 = -Real.log ε :=
    Real.sq_sqrt hlog
  have hrate : C * (A / 2) = (16 / Real.pi) * (-ε * Real.log ε) := by
    dsimp [C, A, midpointLowEnergyScale, causticEnergyWideningWidth]
    rw [mul_pow, hsqrtSq]
    field_simp [ne_of_gt hε, Real.pi_ne_zero]
  calc
    (∫ x in midpointClosedRadialBall A,
        midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤
        ∫ _x in midpointClosedRadialBall A, C
          ∂standardGaussianMeasure := hmono
    _ = C * (standardGaussianMeasure
          (midpointClosedRadialBall A)).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]
    _ ≤ C * (A / 2) := mul_le_mul_of_nonneg_left hmass hC
    _ = (16 / Real.pi) * (-ε * Real.log ε) := hrate

/-- The complete adaptive origin branch is the shrinking regular microbranch
plus an energy-separated halo. -/
theorem midpointAdaptiveOriginContribution_le
    {ε : ℝ} (hε : 0 < ε) (hεHalf : ε ≤ 1 / 2)
    (hscale : midpointLowEnergyScale ε ≤ 1 / 12) :
    midpointAdaptiveOriginContribution ε ≤
      (2 / Real.pi) * ε + (16 / Real.pi) * (-ε * Real.log ε) := by
  let H := midpointAdaptiveOriginBranch ε \
    midpointLowEnergyWidening Real.pi ε
  let Q := midpointAdaptiveOriginBranch ε ∩
    midpointLowEnergyWidening Real.pi ε
  let B := midpointClosedRadialBall (16 * midpointLowEnergyScale ε ^ 2)
  have hInt := integrable_midpointRescaledDenominatorIntegrand
    (κ := Real.pi) hε
  have hnonneg : ∀ᵐ x ∂standardGaussianMeasure,
      0 ≤ midpointRescaledDenominatorIntegrand Real.pi ε x :=
    Filter.Eventually.of_forall
      (midpointRescaledDenominatorIntegrand_nonneg hε)
  have hHMeas : MeasurableSet H :=
    (measurableSet_midpointAdaptiveOriginBranch ε).diff
      (measurableSet_midpointLowEnergyWidening Real.pi ε)
  have hQMeas : MeasurableSet Q :=
    (measurableSet_midpointAdaptiveOriginBranch ε).inter
      (measurableSet_midpointLowEnergyWidening Real.pi ε)
  have hsplit : midpointAdaptiveOriginContribution ε =
      (∫ x in H, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) +
      ∫ x in Q, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure := by
    have hdis : Disjoint H Q := by
      rw [Set.disjoint_left]
      intro x hxH hxQ
      exact hxH.2 hxQ.2
    have hunion := MeasureTheory.setIntegral_union
      hdis hQMeas hInt.integrableOn hInt.integrableOn
    have hHUQ : H ∪ Q = midpointAdaptiveOriginBranch ε := by
      ext x
      simp [H, Q]
    rw [hHUQ] at hunion
    simpa [midpointAdaptiveOriginContribution, H, Q] using hunion
  have hQSub : Q ⊆ B := by
    exact adaptiveOrigin_inter_lowEnergy_subset_microball
      hε hεHalf hscale
  have hHBound :
      (∫ x in H, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤ (2 / Real.pi) * ε := by
    apply setIntegral_energySeparated_le hε
      (hεHalf.trans (by norm_num)) hHMeas
    intro x hx
    exact le_of_not_gt hx.2
  have hQBound :
      (∫ x in Q, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤
      ∫ x in B, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure := by
    apply setIntegral_mono_set hInt.integrableOn
    · exact Filter.Eventually.of_forall
        (midpointRescaledDenominatorIntegrand_nonneg hε)
    · exact Filter.Eventually.of_forall fun x hx => hQSub hx
  rw [hsplit]
  calc
    (∫ x in H, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) +
        (∫ x in Q, midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure) ≤
      (2 / Real.pi) * ε +
        ∫ x in B, midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure := add_le_add hHBound hQBound
    _ ≤ (2 / Real.pi) * ε + (16 / Real.pi) * (-ε * Real.log ε) :=
      by
        have hmicro :
            (∫ x in B, midpointRescaledDenominatorIntegrand Real.pi ε x
              ∂standardGaussianMeasure) ≤
              (16 / Real.pi) * (-ε * Real.log ε) := by
          simpa [B] using setIntegral_midpoint_regular_microball_le hε
            (hεHalf.trans (by norm_num))
        exact add_le_add (le_refl ((2 / Real.pi) * ε)) hmicro

theorem neg_mul_log_tendsto_zero :
    Tendsto (fun ε : ℝ => -ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun ε : ℝ => ε * Real.log ε) 0 :=
    Real.continuous_mul_log.continuousAt
  have h := hcont.tendsto.neg.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  simpa using h

theorem midpointLowEnergyScale_sq_tendsto_zero :
    Tendsto (fun ε : ℝ => midpointLowEnergyScale ε ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hprod :=
    (tendsto_id.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)).mul
      neg_mul_log_tendsto_zero
  have hprod' : Tendsto (fun ε : ℝ => ε * (-ε * Real.log ε))
      (𝓝[>] 0) (𝓝 0) := by simpa using hprod
  apply hprod'.congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with ε hε
  have hlog : 0 ≤ -Real.log ε :=
    neg_nonneg.mpr (Real.log_nonpos hε.1.le hε.2)
  unfold midpointLowEnergyScale causticEnergyWideningWidth
  rw [mul_pow, Real.sq_sqrt hlog]
  ring

/-- The regular origin contribution is negligible at the caustic
codimension-one scale. -/
theorem midpointAdaptiveOriginContribution_tendsto_zero :
    Tendsto midpointAdaptiveOriginContribution (𝓝[>] 0) (𝓝 0) := by
  have hscale : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      midpointLowEnergyScale ε ≤ 1 / 12 := by
    have hsquare := midpointLowEnergyScale_sq_tendsto_zero.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 / 12) ^ 2))
    filter_upwards [hsquare,
      Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hs hε
    have hw0 : 0 ≤ midpointLowEnergyScale ε := by
      unfold midpointLowEnergyScale causticEnergyWideningWidth
      exact mul_nonneg hε.1.le (Real.sqrt_nonneg _)
    exact ((sq_lt_sq₀ hw0 (by norm_num)).mp hs).le
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ midpointAdaptiveOriginContribution ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    unfold midpointAdaptiveOriginContribution
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall
      (midpointRescaledDenominatorIntegrand_nonneg hε)
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      midpointAdaptiveOriginContribution ε ≤
        (2 / Real.pi) * ε + (16 / Real.pi) * (-ε * Real.log ε) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
      hscale] with ε hε hs
    exact midpointAdaptiveOriginContribution_le hε.1 hε.2 hs
  have hrate : Tendsto
      (fun ε : ℝ =>
        (2 / Real.pi) * ε + (16 / Real.pi) * (-ε * Real.log ε))
      (𝓝[>] 0) (𝓝 0) := by
    have hlinear : Tendsto (fun ε : ℝ => (2 / Real.pi) * ε)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds : Tendsto
        (fun _ : ℝ => 2 / Real.pi) (𝓝[>] 0) (𝓝 (2 / Real.pi))).mul
          (tendsto_id.mono_left
            (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
    have hlog : Tendsto
        (fun ε : ℝ => (16 / Real.pi) * (-ε * Real.log ε))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds : Tendsto
        (fun _ : ℝ => 16 / Real.pi) (𝓝[>] 0) (𝓝 (16 / Real.pi))).mul
          neg_mul_log_tendsto_zero)
    simpa using hlinear.add hlog
  exact squeeze_zero' hnonneg hupper hrate

/-- Every point in the added halo is genuinely energy separated.  This is a
derived set fact, not an assumed inclusion. -/
theorem midpointLowEnergyScale_le_norm_of_mem_addedHalo
    {ε : ℝ} {x : ℝ × ℝ} (hx : x ∈ midpointAdaptiveAddedHalo ε) :
    midpointLowEnergyScale ε ≤
      ‖ouContractedInterpolation Real.pi (ε ^ 2) (1 / 2 : ℝ) x‖ := by
  exact le_of_not_gt hx.2

/-- The entire added halo has `O(epsilon)` contribution at the true
codimension-one normalization.  This estimate is independent of how many
integer tubes meet the set. -/
theorem setIntegral_midpointAdaptiveAddedHalo_le
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ x in midpointAdaptiveAddedHalo ε,
        midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤
      (2 / Real.pi) * ε := by
  let S := midpointAdaptiveAddedHalo ε
  let C := (2 / Real.pi) * ε
  have hS : MeasurableSet S := measurableSet_midpointAdaptiveAddedHalo ε
  have hInt := integrable_midpointRescaledDenominatorIntegrand
    (κ := Real.pi) hε
  have hmono :
      (∫ x in S, midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure) ≤
        ∫ _x in S, C ∂standardGaussianMeasure := by
    apply setIntegral_mono_on hInt.integrableOn integrableOn_const hS
    intro x hx
    exact midpointRescaledDenominatorIntegrand_le_epsilon_of_energySeparated
      hε hε1 (midpointLowEnergyScale_le_norm_of_mem_addedHalo hx)
  have hmassENN : standardGaussianMeasure S ≤ 1 := by
    calc
      standardGaussianMeasure S ≤ standardGaussianMeasure Set.univ :=
        measure_mono (subset_univ S)
      _ = 1 := measure_univ
  have hmass : (standardGaussianMeasure S).toReal ≤ 1 := by
    have hreal := ENNReal.toReal_mono
      (show (1 : ENNReal) ≠ ⊤ by simp) hmassENN
    simpa using hreal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    (∫ x in S, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤
        ∫ _x in S, C ∂standardGaussianMeasure := hmono
    _ = C * (standardGaussianMeasure S).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hmass hC
    _ = (2 / Real.pi) * ε := by simp [C]

/-- The added halo vanishes along the full positive epsilon filter.  No
subsequence and no lower bound on any selected `delta_n` is used. -/
theorem midpointAdaptiveAddedHalo_tendsto_zero :
    Tendsto
      (fun ε : ℝ =>
        ∫ x in midpointAdaptiveAddedHalo ε,
          midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ∫ x in midpointAdaptiveAddedHalo ε,
        midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun x => by
      unfold midpointRescaledDenominatorIntegrand
      exact mul_nonneg hε.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hε) (by norm_num)) _ _)
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ x in midpointAdaptiveAddedHalo ε,
        midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤ (2 / Real.pi) * ε := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with ε hε
    exact setIntegral_midpointAdaptiveAddedHalo_le hε.1 hε.2
  have hlim : Tendsto (fun ε : ℝ => (2 / Real.pi) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
  exact squeeze_zero' hnonneg hupper hlim

end

end VPSP.RadialTwistMidpointLowEnergyWideningCover

#print axioms VPSP.RadialTwistMidpointLowEnergyWideningCover.midpointLowEnergyWidening_subset_adaptive_cover
#print axioms VPSP.RadialTwistMidpointLowEnergyWideningCover.midpointAdaptiveOriginContribution_tendsto_zero
#print axioms VPSP.RadialTwistMidpointLowEnergyWideningCover.setIntegral_midpointAdaptiveAddedHalo_le
#print axioms VPSP.RadialTwistMidpointLowEnergyWideningCover.midpointAdaptiveAddedHalo_tendsto_zero
