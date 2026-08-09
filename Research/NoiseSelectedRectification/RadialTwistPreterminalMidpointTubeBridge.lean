import Research.NoiseSelectedRectification.RadialTwistPreterminalPhysicalSymmetry
import Research.NoiseSelectedRectification.RadialTwistMidpointAdaptiveTubeSeries

/-!
# Fixed-partition bridge for midpoint adaptive caustic tubes

The midpoint scalar asymptotics are proved using shrinking, target-specific
integer tubes.  N5 may use those estimates only after locating them inside
the fixed physical allocation.  This file begins that bridge on the positive
integer tail: whenever the adaptive squared-radius width is no larger than
the fixed physical half-width, every positive adaptive tube belongs to the
literal `caustic` component.

No limit is claimed here.  The negative finite prefix and the resulting
complement estimates remain separate obligations of the scalar proof.
-/

namespace VPSP.RadialTwistPreterminalMidpointTubeBridge

open Filter Set
open scoped Topology
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistBalancedPhaseGeometry
open VPSP.RadialTwistBalancedPhaseCovering
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistPreterminalPhysicalAllocation
open VPSP.RadialTwistMidpointLowEnergyWideningCover
open VPSP.RadialTwistMidpointAdaptiveTubeSeries

noncomputable section

/-- A positive integer adaptive midpoint tube is contained in its corresponding
fixed caustic annulus once the adaptive width fits the fixed physical width.
Both sides are literal squared-radius intervals around the same exact root. -/
theorem midpointAdaptivePositiveTube_subset_preterminalCaustic
    {epsilon : ℝ} (hwidth : midpointAdaptiveSquaredRadiusWidth epsilon ≤
      preterminalCausticHalfWidth Real.pi) (n : ℕ) :
    midpointAdaptiveIntegerPhaseTube epsilon (n : ℤ) ⊆
      preterminalCausticSourceTube Real.pi n := by
  intro x hx
  change radiusSquared x ∈ integerCausticRadiusTube Real.pi
    (midpointAdaptiveSquaredRadiusWidth epsilon) (n : ℤ) at hx
  change radiusSquared x ∈ positiveCausticTube Real.pi
    (preterminalCausticHalfWidth Real.pi) n
  rw [integerCausticRadiusTube, mem_Icc] at hx
  rw [integerCausticRadiusSq_ofNat] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The shrinking midpoint width eventually fits the fixed physical caustic
width.  The bound is not a new schedule assumption: it is a consequence of
the previously proved adaptive-width convergence. -/
theorem eventually_midpointAdaptiveWidth_le_preterminalCausticHalfWidth :
    ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      midpointAdaptiveSquaredRadiusWidth epsilon ≤ preterminalCausticHalfWidth Real.pi := by
  exact midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually
    (Iic_mem_nhds (preterminalCausticHalfWidth_pos Real.pi_pos))

/-- Consequently the complete positive-index part of the adaptive tube
family is eventually contained in the fixed literal caustic component. -/
theorem eventually_iUnion_midpointAdaptivePositiveTubes_subset_preterminalCaustic :
    ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      (⋃ n : ℕ, midpointAdaptiveIntegerPhaseTube epsilon (n : ℤ)) ⊆
        preterminalCausticSourceSet Real.pi := by
  filter_upwards [eventually_midpointAdaptiveWidth_le_preterminalCausticHalfWidth]
    with epsilon hwidth
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  apply Set.mem_iUnion.mpr
  exact ⟨n, midpointAdaptivePositiveTube_subset_preterminalCaustic hwidth n hn⟩

/-- A negative integer midpoint tube lies in the bounded exterior whenever
the adaptive squared-radius width is at most one half.  This keeps the finite
negative physical prefix visible in the fixed `exterior` label rather than
silently discarding it from the all-integer adaptive family. -/
theorem midpointAdaptiveNegativeTube_subset_preterminalExterior
    {epsilon : ℝ} (hwidth : midpointAdaptiveSquaredRadiusWidth epsilon ≤ 1 / 2)
    (n : ℤ) (hn : n < 0) :
    midpointAdaptiveIntegerPhaseTube epsilon n ⊆ preterminalExteriorSourceSet := by
  intro x hx
  change radiusSquared x ∈ integerCausticRadiusTube Real.pi
    (midpointAdaptiveSquaredRadiusWidth epsilon) n at hx
  have hcenter : integerCausticRadiusSq Real.pi n = 5 + 2 * (n : ℝ) := by
    unfold integerCausticRadiusSq
    field_simp [Real.pi_ne_zero]
    ring
  rw [integerCausticRadiusTube, mem_Icc, hcenter] at hx
  change radiusSquared x < 4
  have hnle : n ≤ -1 := by omega
  have hnreal : (n : ℝ) ≤ -1 := by exact_mod_cast hnle
  linarith [hx.2]

/-- The entire negative-index adaptive subfamily therefore belongs to the
fixed exterior under the same small-width regime. -/
theorem iUnion_midpointAdaptiveNegativeTubes_subset_preterminalExterior
    {epsilon : ℝ} (hwidth : midpointAdaptiveSquaredRadiusWidth epsilon ≤ 1 / 2) :
    (⋃ n : {n : ℤ // n < 0}, midpointAdaptiveIntegerPhaseTube epsilon n) ⊆
      preterminalExteriorSourceSet := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  exact midpointAdaptiveNegativeTube_subset_preterminalExterior hwidth n n.property hn

/-- The all-integer adaptive caustic family is eventually located in the
fixed two-component part of the physical allocation: positive phases belong
to `caustic`, while the negative prefix belongs to `exterior`. -/
theorem eventually_midpointAdaptiveCausticTubeUnion_subset_caustic_union_exterior :
    ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      midpointAdaptiveCausticTubeUnion epsilon ⊆
        preterminalCausticSourceSet Real.pi ∪ preterminalExteriorSourceSet := by
  have hhalf : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      midpointAdaptiveSquaredRadiusWidth epsilon ≤ 1 / 2 :=
    midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [eventually_midpointAdaptiveWidth_le_preterminalCausticHalfWidth, hhalf]
    with epsilon hfixed hsmall
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  by_cases hnnonneg : 0 ≤ n
  · have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnnonneg
    apply Or.inl
    apply Set.mem_iUnion.mpr
    refine ⟨n.toNat, ?_⟩
    have hn' : x ∈ midpointAdaptiveIntegerPhaseTube epsilon (n.toNat : ℤ) := by
      simpa [hn_eq] using hn
    exact midpointAdaptivePositiveTube_subset_preterminalCaustic hfixed n.toNat hn'
  · apply Or.inr
    exact midpointAdaptiveNegativeTube_subset_preterminalExterior hsmall n
      (lt_of_not_ge hnnonneg) hn

end

end VPSP.RadialTwistPreterminalMidpointTubeBridge

#print axioms
  VPSP.RadialTwistPreterminalMidpointTubeBridge.midpointAdaptivePositiveTube_subset_preterminalCaustic
#print axioms
  VPSP.RadialTwistPreterminalMidpointTubeBridge.eventually_midpointAdaptiveWidth_le_preterminalCausticHalfWidth
#print axioms
  VPSP.RadialTwistPreterminalMidpointTubeBridge.eventually_iUnion_midpointAdaptivePositiveTubes_subset_preterminalCaustic
#print axioms
  VPSP.RadialTwistPreterminalMidpointTubeBridge.midpointAdaptiveNegativeTube_subset_preterminalExterior
#print axioms
  VPSP.RadialTwistPreterminalMidpointTubeBridge.iUnion_midpointAdaptiveNegativeTubes_subset_preterminalExterior
#print axioms
  VPSP.RadialTwistPreterminalMidpointTubeBridge.eventually_midpointAdaptiveCausticTubeUnion_subset_caustic_union_exterior
