import Research.NoiseSelectedRectification.N3SingletonDiracBLAssembly20260926

/-!
# N3 explicit Dirac test consequence

This file extracts the pointwise observable statement hidden in the
bounded-Lipschitz Dirac convergence predicate.  It is deliberately a
caller-level middleware theorem: once the actual posterior-law convergence
has been proved, every unit bounded-Lipschitz observable converges to its
value at the Dirac point.  No transport or cell estimate is inferred here.
-/
namespace VPSP.N3DiracExplicitTestConsequence20260926

open Set MeasureTheory Filter Topology
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

/-- Pointwise observable form of bounded-Lipschitz convergence to a Dirac law. -/
theorem tendsto_integral_test_to_eval_of_dirac
    (law : ℝ → Measure X) (x : X)
    (hconv : BoundedLipschitzConverges law (Measure.dirac x))
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test) :
    Tendsto (fun epsilon : ℝ => ∫ y, test y ∂law epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (test x)) := by
  have h := hconv test htest
  rw [integral_dirac' test x htest.measurable.stronglyMeasurable] at h
  exact h

/-- The constant-one observable is an explicit normalization consequence of
Dirac BL convergence.  It is useful for checking that the pushed laws retain
unit total mass in the limit, while remaining independent of any geometric
cell estimate. -/
theorem tendsto_integral_const_one_of_dirac
    (law : ℝ → Measure X) (x : X)
    (hconv : BoundedLipschitzConverges law (Measure.dirac x)) :
    Tendsto (fun epsilon : ℝ => ∫ _y, (1 : ℝ) ∂law epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  refine tendsto_integral_test_to_eval_of_dirac law x hconv
    (fun _y : X => (1 : ℝ)) ?_
  constructor
  · intro _y
    norm_num
  · apply LipschitzWith.of_dist_le_mul
    intro y z
    simp

end
end VPSP.N3DiracExplicitTestConsequence20260926

#print axioms VPSP.N3DiracExplicitTestConsequence20260926.tendsto_integral_test_to_eval_of_dirac
