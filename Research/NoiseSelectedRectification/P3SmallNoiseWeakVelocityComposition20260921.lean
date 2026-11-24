import Research.NoiseSelectedRectification.G2_3CountableDisjointFullBLConvergence20260919
import Research.NoiseSelectedRectification.G3_1ConditionalVelocityWeakBridge20260918

/-!
# Conditional small-noise weak-velocity composition

A finite-noise weak transport identity does not by itself survive a small-noise
limit.  This module records the exact sufficient composition: pointwise-in-time
bounded-Lipschitz convergence of the laws and convergence of the *integrated*
velocity pairings for every test and time interval.  The latter is the genuine
noise-uniform source obligation; it is not inferred from fixed-noise velocity
calibration or from BL convergence alone.
-/

namespace VPSP.P3SmallNoiseWeakVelocityComposition20260921

open Filter MeasureTheory Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

/-- A measure curve satisfies the integrated weak velocity identity against
unit bounded-Lipschitz tests.  This is a project-level test-class predicate,
not a supremum bounded-Lipschitz metric and not a claim of distributional
PDE regularity for arbitrary compactly supported `C¹` tests. -/
def HasUnitBLWeakVelocityIdentity
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : ℝ → Measure X) (velocityPairing : (X → ℝ) → ℝ → ℝ) : Prop :=
  ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ s t : ℝ,
    (∫ x, test x ∂law t) - (∫ x, test x ∂law s) =
      ∫ r in s..t, velocityPairing test r

/-- The strongest direct small-noise composition available from the G2-3 BL
interface and a finite-noise velocity bridge.  It preserves every source-limit
hypothesis explicitly: in particular, `hsource` is convergence of interval
integrals, which is stronger than pointwise convergence of velocity fields and
is the step requiring a noise-uniform integrable majorant in concrete PDE
applications. -/
theorem hasUnitBLWeakVelocityIdentity_of_smallNoiseBL_and_source_limit
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : ℝ → ℝ → Measure X) (limitLaw : ℝ → Measure X)
    (velocityPairing : ℝ → (X → ℝ) → ℝ → ℝ)
    (limitVelocityPairing : (X → ℝ) → ℝ → ℝ)
    (hfinite : ∀ epsilon : ℝ,
      HasUnitBLWeakVelocityIdentity (law epsilon) (velocityPairing epsilon))
    (hlaw : ∀ time : ℝ,
      BoundedLipschitzConverges (fun epsilon : ℝ => law epsilon time)
        (limitLaw time))
    (hsource : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ s t : ℝ,
      Tendsto (fun epsilon : ℝ =>
        ∫ r in s..t, velocityPairing epsilon test r)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in s..t, limitVelocityPairing test r))) :
    HasUnitBLWeakVelocityIdentity limitLaw limitVelocityPairing := by
  intro test htest s t
  have ht := hlaw t test htest
  have hs := hlaw s test htest
  have hleft : Tendsto (fun epsilon : ℝ =>
      (∫ x, test x ∂law epsilon t) - (∫ x, test x ∂law epsilon s))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ x, test x ∂limitLaw t) - (∫ x, test x ∂limitLaw s))) :=
    ht.sub hs
  have hright := hsource test htest s t
  have heq : (∫ x, test x ∂limitLaw t) - (∫ x, test x ∂limitLaw s) =
      ∫ r in s..t, limitVelocityPairing test r := by
    apply tendsto_nhds_unique hleft
    apply hright.congr'
    filter_upwards with epsilon
    exact (hfinite epsilon test htest s t).symm
  exact heq

/-- A one-test specialization, useful when the finite-noise identity comes
from `boundedC1_conditional_velocity_identity`.  It makes clear that the
conditional bridge and G2-3 law convergence compose once the corresponding
interval source limit has actually been proved. -/
theorem weakVelocityIdentity_of_smallNoiseBL_and_one_source_limit
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : ℝ → ℝ → Measure X) (limitLaw : ℝ → Measure X)
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test)
    (velocityPairing : ℝ → ℝ → ℝ) (limitVelocityPairing : ℝ → ℝ)
    (s t : ℝ)
    (hfinite : ∀ epsilon : ℝ,
      (∫ x, test x ∂law epsilon t) - (∫ x, test x ∂law epsilon s) =
        ∫ r in s..t, velocityPairing epsilon r)
    (hlaw : ∀ time : ℝ,
      BoundedLipschitzConverges (fun epsilon : ℝ => law epsilon time)
        (limitLaw time))
    (hsource : Tendsto (fun epsilon : ℝ =>
      ∫ r in s..t, velocityPairing epsilon r)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in s..t, limitVelocityPairing r))) :
    (∫ x, test x ∂limitLaw t) - (∫ x, test x ∂limitLaw s) =
      ∫ r in s..t, limitVelocityPairing r := by
  have ht := hlaw t test htest
  have hs := hlaw s test htest
  have hleft : Tendsto (fun epsilon : ℝ =>
      (∫ x, test x ∂law epsilon t) - (∫ x, test x ∂law epsilon s))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ x, test x ∂limitLaw t) - (∫ x, test x ∂limitLaw s))) :=
    ht.sub hs
  apply tendsto_nhds_unique hleft
  apply hsource.congr'
  filter_upwards with epsilon
  exact (hfinite epsilon).symm

end
end VPSP.P3SmallNoiseWeakVelocityComposition20260921

#print axioms VPSP.P3SmallNoiseWeakVelocityComposition20260921.hasUnitBLWeakVelocityIdentity_of_smallNoiseBL_and_source_limit
#print axioms VPSP.P3SmallNoiseWeakVelocityComposition20260921.weakVelocityIdentity_of_smallNoiseBL_and_one_source_limit
