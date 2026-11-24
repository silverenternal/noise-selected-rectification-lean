import Research.NoiseSelectedRectification.P2BoundedLipschitzWeakTopology

/-! A small composition rule for posterior-law reassembly.  It allows a
literal posterior law to be replaced, eventually at positive noise, by an
already verified witness law while retaining the BL limit.  The equality is
required for every unit-BL observable, so this is not a selected-core
substitution. -/

namespace VPSP.P2PosteriorReassemblyComposition

open Filter Topology MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

theorem boundedLipschitzConverges_of_eventual_observable_reassembly
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law witness : ℝ → Measure X) (limitLaw : Measure X)
    (hwitness : BoundedLipschitzConverges witness limitLaw)
    (hreassembly : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (∫ x, test x ∂law epsilon) = ∫ x, test x ∂witness epsilon) :
    BoundedLipschitzConverges law limitLaw := by
  intro test htest
  have h := hwitness test htest
  apply h.congr'
  filter_upwards [hreassembly test htest] with epsilon heq
  exact heq.symm

end
end VPSP.P2PosteriorReassemblyComposition

#print axioms VPSP.P2PosteriorReassemblyComposition.boundedLipschitzConverges_of_eventual_observable_reassembly
