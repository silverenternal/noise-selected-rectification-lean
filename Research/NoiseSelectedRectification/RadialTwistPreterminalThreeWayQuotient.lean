import Research.NoiseSelectedRectification.RadialTwistPreterminalPhysicalComponents
import Research.NoiseSelectedRectification.RadialTwistMidpointPosteriorVelocity

/-!
# One physical three-way quotient for the actual preterminal posterior

The radial calibration has three geometrically distinct source pieces:
regular remote source, caustic remote source, and the bounded exterior.  A
valid posterior comparison must not estimate a scalar denominator on one
partition and a vector numerator on another.  This file gives a single named
quotient whose six components all use the same `(κ,c,t,z)` and the same fixed
physical allocation.

This is a finite-noise identity only.  In particular, it proves neither a
zero-refresh component limit nor an endpoint ODE statement.  Those analytic
obligations remain explicitly separated in the N5 plan.
-/

namespace VPSP.RadialTwistPreterminalThreeWayQuotient

open VPSP.PosteriorMultibranchQuotient
open VPSP.RadialTwistPreterminalPhysicalAllocation
open VPSP.RadialTwistPreterminalPhysicalComponents
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistMidpointPosteriorVelocity

noncomputable section

/-- The literal source part selected by the radial calibration.  It is a
geometric source label, not a limit-dependent bookkeeping label. -/
inductive PreterminalPhysicalPart where
  | regular
  | caustic
  | exterior
  deriving DecidableEq, Repr

/-- Each label denotes one of the fixed physical source sets.  Consequently
the allocation does not depend on refresh, observation time, or target. -/
def preterminalPhysicalSource (κ : ℝ) : PreterminalPhysicalPart → Set (ℝ × ℝ)
  | .regular => preterminalRegularSourceSet κ
  | .caustic => preterminalCausticSourceSet κ
  | .exterior => preterminalExteriorSourceSet

/-- Scalar evidence contribution on the literal labelled physical part. -/
def preterminalScalarPart (κ c t : ℝ) (z : ℝ × ℝ)
    (part : PreterminalPhysicalPart) : ℝ :=
  preterminalScalarComponent κ c t z (preterminalPhysicalSource κ part)

/-- Vector numerator contribution on the same literal labelled physical
part and the same observation parameters as `preterminalScalarPart`. -/
def preterminalVectorPart (κ c t : ℝ) (z : ℝ × ℝ)
    (part : PreterminalPhysicalPart) : ℝ × ℝ :=
  preterminalVectorComponent κ c t z (preterminalPhysicalSource κ part)

/-- The only three-way quotient allowed in the radial preterminal route. -/
def preterminalThreeWayVelocity (κ c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  branchVelocity
    (preterminalVectorPart κ c t z .regular +
      preterminalVectorPart κ c t z .caustic +
        preterminalVectorPart κ c t z .exterior)
    (preterminalScalarPart κ c t z .regular +
      preterminalScalarPart κ c t z .caustic +
        preterminalScalarPart κ c t z .exterior)

/-- The actual positive-refresh posterior is exactly the named three-way
quotient.  This is stronger than recording two unrelated decompositions:
the numerator and denominator have the same labels, source sets, target, and
time at the point where the quotient is formed. -/
theorem posteriorVelocity_eq_preterminalThreeWayVelocity
    {κ c t : ℝ} (hκ : 0 < κ) (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    posteriorVelocity κ c t z = preterminalThreeWayVelocity κ c t z := by
  change branchVelocity (posteriorNumerator κ c t z) (posteriorDenominatorReal κ c t z) = _
  rw [posteriorNumerator_eq_preterminalVectorComponents hκ hc ht z,
    posteriorDenominatorReal_eq_preterminalScalarComponents hκ hc ht z]
  rfl

/-- The physical allocation used by the quotient is an exact source cover;
this certificate is independent of all observation parameters. -/
theorem preterminalPhysicalSource_partition (κ : ℝ) :
    preterminalPhysicalSource κ .regular ∪ preterminalPhysicalSource κ .caustic ∪
        preterminalPhysicalSource κ .exterior = Set.univ := by
  simpa [preterminalPhysicalSource] using preterminal_source_partition κ

/-- The regular and caustic labelled pieces are disjoint. -/
theorem disjoint_preterminalPhysicalSource_regular_caustic (κ : ℝ) :
    Disjoint (preterminalPhysicalSource κ .regular)
      (preterminalPhysicalSource κ .caustic) := by
  simpa [preterminalPhysicalSource] using disjoint_preterminalRegular_caustic κ

/-- The exterior and regular labelled pieces are disjoint. -/
theorem disjoint_preterminalPhysicalSource_exterior_regular (κ : ℝ) :
    Disjoint (preterminalPhysicalSource κ .exterior)
      (preterminalPhysicalSource κ .regular) := by
  simpa [preterminalPhysicalSource] using disjoint_preterminalExterior_regular κ

/-- The exterior and caustic labelled pieces are disjoint under the physical
positive-twist regime used throughout the calibration. -/
theorem disjoint_preterminalPhysicalSource_exterior_caustic
    {κ : ℝ} (hκ : 0 < κ) :
    Disjoint (preterminalPhysicalSource κ .exterior)
      (preterminalPhysicalSource κ .caustic) := by
  simpa [preterminalPhysicalSource] using disjoint_preterminalExterior_caustic hκ

/-- At the symmetric midpoint observation, the shared three-way quotient is
exactly zero for every positive refresh.  This transports the *actual*
finite-noise reflection cancellation through the common physical allocation;
it is not a generic preterminal field limit. -/
theorem midpoint_preterminalThreeWayVelocity_zero
    {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    preterminalThreeWayVelocity κ c (1 / 2 : ℝ) (0 : ℝ × ℝ) = 0 := by
  rw [← posteriorVelocity_eq_preterminalThreeWayVelocity hκ hc (by norm_num)
    (0 : ℝ × ℝ)]
  exact midpoint_posteriorVelocity_zero hc

end

end VPSP.RadialTwistPreterminalThreeWayQuotient

#print axioms
  VPSP.RadialTwistPreterminalThreeWayQuotient.posteriorVelocity_eq_preterminalThreeWayVelocity
#print axioms
  VPSP.RadialTwistPreterminalThreeWayQuotient.preterminalPhysicalSource_partition
#print axioms
  VPSP.RadialTwistPreterminalThreeWayQuotient.midpoint_preterminalThreeWayVelocity_zero
