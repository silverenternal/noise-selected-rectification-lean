import Research.NoiseSelectedRectification.N3SingletonPhysicalRatioAssembly20260926

/-!
# N3 singleton bounded-Lipschitz assembly

This is the explicit one-cell specialization of the actual pushed-posterior
bounded-Lipschitz interface.  The singleton ratio theorem is applied
separately to every unit bounded-Lipschitz test and then identified with the
candidate limit law.  All cell, cemetery, and denominator limits remain
caller hypotheses; no physical transport or cross-cell tail estimate is
inferred here.
-/
namespace VPSP.N3SingletonBLAssembly20260926

open Set MeasureTheory Filter Topology
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N3SingletonPhysicalRatioAssembly20260926

noncomputable section

variable {Source X : Type*} [MeasurableSpace Source]
  {baseMeasure : Measure Source}
  [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

/-- Explicit singleton bounded-Lipschitz assembly for the literal pushed
posterior law.  The numerator limits may depend on the test, while the cell
and cemetery masses are common denominator limits.  The final law identity is
supplied by the caller, so this theorem is middleware rather than a geometric
or transport result. -/
theorem boundedLipschitzConverges_of_eventual_singleton_support
    (allocation : PhysicalTubeAllocation Source)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X)
    (htransport : ∀ epsilon, Measurable (transport epsilon))
    (n : ℕ)
    (limitLaw : Measure X)
    (cellNumLimit : (X → ℝ) → ℝ)
    (cellMassLimit cemeteryMassLimit : ℝ)
    (cemeteryNumLimit : (X → ℝ) → ℝ)
    (hsupport : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      ∀ m : ℕ, m ≠ n → allocation.cell e m = (∅ : Set Source))
    (hcellNum : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      Tendsto
        (fun e => allocatedTubeNumerator allocation kernel transport test e n)
        (𝓝[>] (0 : ℝ)) (𝓝 (cellNumLimit test)))
    (hcellMass : Tendsto
      (fun e => ∫ x in allocation.cell e n, kernel.density e x ∂baseMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 cellMassLimit))
    (hcemNum : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      Tendsto
        (fun e => cemeteryTubeNumerator allocation kernel transport test e)
        (𝓝[>] (0 : ℝ)) (𝓝 (cemeteryNumLimit test)))
    (hcemMass : Tendsto
      (fun e => ∫ x in allocation.cemetery e, kernel.density e x ∂baseMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 cemeteryMassLimit))
    (hden_ne : cellMassLimit + cemeteryMassLimit ≠ 0)
    (hlimitLaw : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) =
        (cellNumLimit test + cemeteryNumLimit test) /
          (cellMassLimit + cemeteryMassLimit)) :
    BoundedLipschitzConverges
      (fun e => pushedPosteriorLaw kernel transport e) limitLaw := by
  intro test htest
  have h := tendsto_singleton_pushed_observable_of_eventual_singleton_support
    allocation kernel transport htransport test htest n
    hsupport (hcellNum test htest) hcellMass (hcemNum test htest) hcemMass hden_ne
  simpa [hlimitLaw test htest] using h

end
end VPSP.N3SingletonBLAssembly20260926

#print axioms VPSP.N3SingletonBLAssembly20260926.boundedLipschitzConverges_of_eventual_singleton_support
