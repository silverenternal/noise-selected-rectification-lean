import Research.NoiseSelectedRectification.RadialTwistPreterminalThreeWayQuotient

/-!
# Three-way quotient closure for the actual radial preterminal posterior

The fixed radial allocation has three physical pieces.  This file is the
algebraic endpoint of the corresponding analytic programme: convergence of
all three scalar evidence contributions and all three vector numerator
contributions, with a positive *total* limiting evidence, implies convergence
of the genuine finite-noise posterior velocity.

No component estimate is postulated as a conclusion here.  In particular,
this theorem does not replace the regular-phase, caustic-phase, or exterior
kernel analysis.  It prevents those analyses from being assembled through a
different source partition once they are available.
-/

namespace VPSP.RadialTwistPreterminalThreeWayQuotientLimit

open Filter Topology
open VPSP.PosteriorMultibranchQuotient
open VPSP.RadialTwistPreterminalThreeWayQuotient
open VPSP.RadialTwistPositiveNoiseVelocity

noncomputable section

/-- Three vector and three scalar component limits close their common
posterior quotient provided the limiting total scalar evidence is positive.
The lower bound is intentionally on the total evidence: no artificial
per-component denominator floor is required. -/
theorem tendsto_threeWayVelocity_of_component_limits
    {A : Type*} {l : Filter A}
    (regularVector causticVector exteriorVector : A → ℝ × ℝ)
    (regularScalar causticScalar exteriorScalar : A → ℝ)
    (regularVectorLimit causticVectorLimit exteriorVectorLimit : ℝ × ℝ)
    (regularScalarLimit causticScalarLimit exteriorScalarLimit : ℝ)
    (hregularVector : Tendsto regularVector l (𝓝 regularVectorLimit))
    (hcausticVector : Tendsto causticVector l (𝓝 causticVectorLimit))
    (hexteriorVector : Tendsto exteriorVector l (𝓝 exteriorVectorLimit))
    (hregularScalar : Tendsto regularScalar l (𝓝 regularScalarLimit))
    (hcausticScalar : Tendsto causticScalar l (𝓝 causticScalarLimit))
    (hexteriorScalar : Tendsto exteriorScalar l (𝓝 exteriorScalarLimit))
    (htotal : 0 < regularScalarLimit + causticScalarLimit + exteriorScalarLimit) :
    Tendsto
      (fun a => branchVelocity
        (regularVector a + causticVector a + exteriorVector a)
        (regularScalar a + causticScalar a + exteriorScalar a))
      l
      (𝓝 (branchVelocity
        (regularVectorLimit + causticVectorLimit + exteriorVectorLimit)
        (regularScalarLimit + causticScalarLimit + exteriorScalarLimit))) := by
  have hvector : Tendsto
      (fun a => regularVector a + causticVector a + exteriorVector a)
      l (𝓝 (regularVectorLimit + causticVectorLimit + exteriorVectorLimit)) := by
    simpa only [add_assoc] using (hregularVector.add hcausticVector).add hexteriorVector
  have hscalar : Tendsto
      (fun a => regularScalar a + causticScalar a + exteriorScalar a)
      l (𝓝 (regularScalarLimit + causticScalarLimit + exteriorScalarLimit)) := by
    simpa only [add_assoc] using (hregularScalar.add hcausticScalar).add hexteriorScalar
  have hinverse := hscalar.inv₀ (ne_of_gt htotal)
  simpa only [branchVelocity] using hinverse.smul hvector

/-- The preceding component convergence also supplies the eventual true
denominator floor required by any later local-uniform estimate. -/
theorem eventually_threeWayDenominator_ge_half_of_component_limits
    {A : Type*} {l : Filter A}
    (regularScalar causticScalar exteriorScalar : A → ℝ)
    (regularScalarLimit causticScalarLimit exteriorScalarLimit : ℝ)
    (hregularScalar : Tendsto regularScalar l (𝓝 regularScalarLimit))
    (hcausticScalar : Tendsto causticScalar l (𝓝 causticScalarLimit))
    (hexteriorScalar : Tendsto exteriorScalar l (𝓝 exteriorScalarLimit))
    (htotal : 0 < regularScalarLimit + causticScalarLimit + exteriorScalarLimit) :
    ∀ᶠ a in l,
      (regularScalarLimit + causticScalarLimit + exteriorScalarLimit) / 2 ≤
        regularScalar a + causticScalar a + exteriorScalar a := by
  have hscalar : Tendsto
      (fun a => regularScalar a + causticScalar a + exteriorScalar a)
      l (𝓝 (regularScalarLimit + causticScalarLimit + exteriorScalarLimit)) := by
    simpa only [add_assoc] using (hregularScalar.add hcausticScalar).add hexteriorScalar
  have hhalf :
      (regularScalarLimit + causticScalarLimit + exteriorScalarLimit) / 2 <
        regularScalarLimit + causticScalarLimit + exteriorScalarLimit := by
    linarith
  filter_upwards [hscalar.eventually (Ioi_mem_nhds hhalf)] with a ha
  exact ha.le

/-- Model-specialized closure: all six limits use the same fixed
`PreterminalPhysicalPart` allocation, the same refresh `c a`, and the same
preterminal `(t,z)` before the true posterior quotient is formed. -/
theorem tendsto_posteriorVelocity_of_preterminalPhysicalPart_limits
    {A : Type*} {l : Filter A} {κ t : ℝ}
    (z : ℝ × ℝ) (c : A → ℝ)
    (regularVectorLimit causticVectorLimit exteriorVectorLimit : ℝ × ℝ)
    (regularScalarLimit causticScalarLimit exteriorScalarLimit : ℝ)
    (hκ : 0 < κ) (hc : ∀ᶠ a in l, 0 < c a) (ht : t < 1)
    (hregularVector : Tendsto
      (fun a => preterminalVectorPart κ (c a) t z .regular) l (𝓝 regularVectorLimit))
    (hcausticVector : Tendsto
      (fun a => preterminalVectorPart κ (c a) t z .caustic) l (𝓝 causticVectorLimit))
    (hexteriorVector : Tendsto
      (fun a => preterminalVectorPart κ (c a) t z .exterior) l (𝓝 exteriorVectorLimit))
    (hregularScalar : Tendsto
      (fun a => preterminalScalarPart κ (c a) t z .regular) l (𝓝 regularScalarLimit))
    (hcausticScalar : Tendsto
      (fun a => preterminalScalarPart κ (c a) t z .caustic) l (𝓝 causticScalarLimit))
    (hexteriorScalar : Tendsto
      (fun a => preterminalScalarPart κ (c a) t z .exterior) l (𝓝 exteriorScalarLimit))
    (htotal : 0 < regularScalarLimit + causticScalarLimit + exteriorScalarLimit) :
    Tendsto (fun a => posteriorVelocity κ (c a) t z) l
      (𝓝 (branchVelocity
        (regularVectorLimit + causticVectorLimit + exteriorVectorLimit)
        (regularScalarLimit + causticScalarLimit + exteriorScalarLimit))) := by
  have hquotient := tendsto_threeWayVelocity_of_component_limits
    (fun a => preterminalVectorPart κ (c a) t z .regular)
    (fun a => preterminalVectorPart κ (c a) t z .caustic)
    (fun a => preterminalVectorPart κ (c a) t z .exterior)
    (fun a => preterminalScalarPart κ (c a) t z .regular)
    (fun a => preterminalScalarPart κ (c a) t z .caustic)
    (fun a => preterminalScalarPart κ (c a) t z .exterior)
    regularVectorLimit causticVectorLimit exteriorVectorLimit
    regularScalarLimit causticScalarLimit exteriorScalarLimit
    hregularVector hcausticVector hexteriorVector
    hregularScalar hcausticScalar hexteriorScalar htotal
  apply hquotient.congr'
  filter_upwards [hc] with a hca
  exact (posteriorVelocity_eq_preterminalThreeWayVelocity hκ hca ht z).symm

end

end VPSP.RadialTwistPreterminalThreeWayQuotientLimit

#print axioms
  VPSP.RadialTwistPreterminalThreeWayQuotientLimit.tendsto_threeWayVelocity_of_component_limits
#print axioms
  VPSP.RadialTwistPreterminalThreeWayQuotientLimit.eventually_threeWayDenominator_ge_half_of_component_limits
#print axioms
  VPSP.RadialTwistPreterminalThreeWayQuotientLimit.tendsto_posteriorVelocity_of_preterminalPhysicalPart_limits
