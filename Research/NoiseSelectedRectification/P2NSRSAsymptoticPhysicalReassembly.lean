import Research.NoiseSelectedRectification.P2PosteriorReassemblyComposition

/-!
# Asymptotic physical posterior reassembly

The compact-core route asks for literal pointwise coverage of an ambient
localization.  For a noncompact physical allocation, the analytically natural
replacement is observable reassembly with a vanishing tail: the local witness
need only agree with the literal posterior up to an error which tends to zero
for every bounded-Lipschitz observable.  This module proves that this is
sufficient for the actual posterior limit.

No tail estimate, allocation, or local chart limit is assumed to have been
derived here.  The result names the precise G1/G2 interface which an
off-fibre Gaussian tail can discharge without a compact-core-gap cover.
-/

namespace VPSP.P2NSRSAsymptoticPhysicalReassembly

open Filter Topology MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

/-- A witness posterior law transfers its bounded-Lipschitz limit to the
literal physical posterior when their observable discrepancy tends to zero.
Unlike eventual equality, this permits a moving noncompact remainder, but
the discrepancy is required for every unit bounded-Lipschitz observable. -/
theorem boundedLipschitzConverges_of_tendsto_observable_reassembly
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law witness : ℝ -> Measure X) (limitLaw : Measure X)
    (hwitness : BoundedLipschitzConverges witness limitLaw)
    (hreassembly : forall test : X -> ℝ, IsUnitBoundedLipschitz test ->
      Tendsto (fun epsilon : ℝ =>
        (∫ x, test x ∂law epsilon) - (∫ x, test x ∂witness epsilon))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    BoundedLipschitzConverges law limitLaw := by
  intro test htest
  have hsum := (hwitness test htest).add (hreassembly test htest)
  convert hsum using 1 <;> simp

/-- A single tail bound is enough to establish the observable reassembly
premise.  In an NSR-S application `tail` can be the literal
posterior mass of a residual-threshold remainder, since a unit
bounded-Lipschitz test has absolute value at most one. -/
theorem boundedLipschitzConverges_of_eventual_observable_tail_bound
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law witness : ℝ -> Measure X) (limitLaw : Measure X)
    (hwitness : BoundedLipschitzConverges witness limitLaw)
    (tail : ℝ -> ℝ) (htail_zero : Tendsto tail (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbound : forall test : X -> ℝ, IsUnitBoundedLipschitz test ->
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        |(∫ x, test x ∂law epsilon) - (∫ x, test x ∂witness epsilon)| <= tail epsilon) :
    BoundedLipschitzConverges law limitLaw := by
  apply boundedLipschitzConverges_of_tendsto_observable_reassembly law witness limitLaw hwitness
  intro test htest
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using
    (squeeze_zero'
      (Filter.Eventually.of_forall fun epsilon => abs_nonneg _)
      (hbound test htest) (by simpa using htail_zero))

end

end VPSP.P2NSRSAsymptoticPhysicalReassembly

#print axioms VPSP.P2NSRSAsymptoticPhysicalReassembly.boundedLipschitzConverges_of_tendsto_observable_reassembly
#print axioms VPSP.P2NSRSAsymptoticPhysicalReassembly.boundedLipschitzConverges_of_eventual_observable_tail_bound
