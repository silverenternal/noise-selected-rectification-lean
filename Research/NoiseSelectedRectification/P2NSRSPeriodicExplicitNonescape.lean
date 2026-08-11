import Research.NoiseSelectedRectification.P2NSRSPeriodicP1Calibration

/-!
# Explicit F-side nonescape for the periodic NSR-S calibration

The general NSR-S allocation is intentionally built from canonical local COV
sources.  For the periodic calibration there is also an independently derived
physical partition in P1.  This file transports its *literal low-energy
cover* through the Euclidean coordinate equivalence and records it as an
F-side fact.  It does not identify the P1 cells with canonical COV cells and
therefore does not smuggle a second allocation into the generic theorem.

Its role is falsification-sensitive: it proves that the periodic witness has
a genuine residual sublevel cover before any posterior estimate is used.
-/

namespace VPSP.P2NSRSPeriodicExplicitNonescape

open MeasureTheory Set
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPromotedComplementTail

noncomputable section

/-- The transported, explicit P1 physical region.  It is a derived set of
the literal periodic residual, not a field of the NSR-S skeleton. -/
def periodicNSRSExplicitPhysicalRegion : Set Plane :=
  {x | planeToPair x ∈ ⋃ i : ℕ, periodicTubeCell 0 i}

/-- The explicit periodic physical region is Borel. -/
theorem measurableSet_periodicNSRSExplicitPhysicalRegion :
    MeasurableSet periodicNSRSExplicitPhysicalRegion := by
  unfold periodicNSRSExplicitPhysicalRegion
  exact (MeasurableSet.iUnion fun i => measurableSet_periodicTubeCell 0 i).preimage
    continuous_planeToPair.measurable

/-- The exact NSR-S residual sublevel of squared level `1/16` is contained in
the transported physical region.  This is a true finite-dimensional geometric
nonescape statement: its proof is only the calibrated energy identity and the
P1 low-energy theorem, with no posterior normaliser or tail assumption. -/
theorem periodicNSRS_lowEnergy_mem_explicitPhysicalRegion
    (x : Plane)
    (hx : residualEnergy periodicNSRSSkeleton x ≤ (1 / 16 : ℝ)) :
    x ∈ periodicNSRSExplicitPhysicalRegion := by
  unfold periodicNSRSExplicitPhysicalRegion
  have henergy := periodicNSRS_residualEnergy_pairToPlane (planeToPair x)
  rw [pairToPlane_planeToPair] at henergy
  have hlow : periodicMixedEnergy (planeToPair x) ≤ (1 / 16 : ℝ) := by
    rw [← henergy]
    exact hx
  exact lowEnergy_mem_periodicAllocatedTubeUnion (planeToPair x) hlow

/-- The same conclusion in the literal squared-residual form used by the
generic posterior modules. -/
theorem periodicNSRS_residual_sq_lowEnergy_mem_explicitPhysicalRegion
    (x : Plane)
    (hx : ‖periodicNSRSSkeleton.residual x‖ ^ 2 ≤ (1 / 16 : ℝ)) :
    x ∈ periodicNSRSExplicitPhysicalRegion := by
  apply periodicNSRS_lowEnergy_mem_explicitPhysicalRegion x
  simpa [residualEnergy] using hx

end

end VPSP.P2NSRSPeriodicExplicitNonescape

#print axioms VPSP.P2NSRSPeriodicExplicitNonescape.measurableSet_periodicNSRSExplicitPhysicalRegion
#print axioms VPSP.P2NSRSPeriodicExplicitNonescape.periodicNSRS_lowEnergy_mem_explicitPhysicalRegion
