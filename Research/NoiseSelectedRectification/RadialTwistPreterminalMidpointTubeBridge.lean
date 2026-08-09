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

open Set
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

end

end VPSP.RadialTwistPreterminalMidpointTubeBridge

#print axioms
  VPSP.RadialTwistPreterminalMidpointTubeBridge.midpointAdaptivePositiveTube_subset_preterminalCaustic
