import Research.NoiseSelectedRectification.N3SingletonBLAssembly20260926

/-!
# N3 singleton Dirac BL caller

A concrete specialization of the singleton bounded-Lipschitz assembly to a
Dirac limit law.  The theorem keeps the scalar ratio identity as an explicit
caller premise; only the identification of integration against a Dirac mass
with evaluation is discharged here.
-/
namespace VPSP.N3SingletonDiracBLAssembly20260926

open Set MeasureTheory Filter Topology
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N3SingletonBLAssembly20260926

noncomputable section

variable {Source X : Type*} [MeasurableSpace Source]
  {baseMeasure : Measure Source}
  [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

/-- Singleton BL assembly when the candidate limit law is a Dirac mass.
The scalar identity `hdirac` is the only law-specific caller premise:
for every unit bounded-Lipschitz test, the assembled limiting ratio equals its
value at `x`.  The geometric, transport, and cell/cemetery limit premises are
inherited unchanged from the generic singleton theorem. -/
theorem boundedLipschitzConverges_of_eventual_singleton_support_dirac
    (allocation : PhysicalTubeAllocation Source)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X)
    (htransport : ∀ epsilon, Measurable (transport epsilon))
    (n : ℕ)
    (x : X)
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
      (fun e => ∫ z in allocation.cell e n, kernel.density e z ∂baseMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 cellMassLimit))
    (hcemNum : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      Tendsto
        (fun e => cemeteryTubeNumerator allocation kernel transport test e)
        (𝓝[>] (0 : ℝ)) (𝓝 (cemeteryNumLimit test)))
    (hcemMass : Tendsto
      (fun e => ∫ z in allocation.cemetery e, kernel.density e z ∂baseMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 cemeteryMassLimit))
    (hden_ne : cellMassLimit + cemeteryMassLimit ≠ 0)
    (hdirac : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      (cellNumLimit test + cemeteryNumLimit test) /
          (cellMassLimit + cemeteryMassLimit) = test x) :
    BoundedLipschitzConverges
      (fun e => pushedPosteriorLaw kernel transport e) (Measure.dirac x) := by
  apply boundedLipschitzConverges_of_eventual_singleton_support
    allocation kernel transport htransport n (Measure.dirac x)
    cellNumLimit cellMassLimit cemeteryMassLimit cemeteryNumLimit hsupport
    hcellNum hcellMass hcemNum hcemMass hden_ne
  intro test htest
  rw [integral_dirac' test x htest.measurable.stronglyMeasurable]
  exact (hdirac test htest).symm

end
end VPSP.N3SingletonDiracBLAssembly20260926

#print axioms VPSP.N3SingletonDiracBLAssembly20260926.boundedLipschitzConverges_of_eventual_singleton_support_dirac
