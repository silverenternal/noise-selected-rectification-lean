import Research.NoiseSelectedRectification.P1StratifiedTaggedPosteriorLaw

/-!
# A sharp G3-1 BL-to-weak-velocity limit interface

Pointwise-in-time bounded-Lipschitz convergence determines the endpoint terms
of a weak continuity equation for a bounded-Lipschitz test.  Passing its
velocity term to the limit needs a separate convergence statement for the
*interval integral* of the velocity pairing.  This module records precisely
that sufficient condition; neither compact-time bounds nor evidence floors
are hidden in it.
-/

namespace VPSP.G3_1BLVelocityWeakLimit20260921

open Filter MeasureTheory Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

/-- Fixed-time BL convergence plus convergence of the interval-integrated
velocity pairing transfers a finite-noise weak identity to the limiting weak
identity.  The pairing convergence is deliberately stated at the interval
level, where compact-time uniform integrability/evidence estimates must be
used by a concrete NSR-S proof. -/
theorem limiting_weak_velocity_identity_of_BL_endpoints_and_pairingIntegral
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : ℝ → ℝ → Measure X) (limitLaw : ℝ → Measure X)
    (pairing : ℝ → ℝ → ℝ) (limitPairing : ℝ → ℝ)
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test) (s t : ℝ)
    (hBL : ∀ r : ℝ, BoundedLipschitzConverges (fun epsilon => law epsilon r)
      (limitLaw r))
    (hfiniteWeak : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x, test x ∂law epsilon t) - (∫ x, test x ∂law epsilon s) =
        ∫ r in s..t, pairing epsilon r)
    (hpairingIntegral : Tendsto (fun epsilon : ℝ => ∫ r in s..t, pairing epsilon r)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in s..t, limitPairing r))) :
    (∫ x, test x ∂limitLaw t) - (∫ x, test x ∂limitLaw s) =
      ∫ r in s..t, limitPairing r := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hBL t test htest).sub (hBL s test htest)) hpairingIntegral
  exact hfiniteWeak

end
end VPSP.G3_1BLVelocityWeakLimit20260921

#print axioms VPSP.G3_1BLVelocityWeakLimit20260921.limiting_weak_velocity_identity_of_BL_endpoints_and_pairingIntegral
