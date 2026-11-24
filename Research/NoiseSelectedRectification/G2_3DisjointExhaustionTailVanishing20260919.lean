import Research.NoiseSelectedRectification.G2_3CountableDisjointBLExhaustion20260919
import Research.NoiseSelectedRectification.G2_3HeadMassLimitTailVanishing20260919

/-!
# G2-3 disjoint exhaustion gives canonical tail vanishing

This is the composition interface for the measure-level part of G2-3.  A
countable pairwise-disjoint measurable family whose union has full law mass is
truncated by finite initial unions.  The resulting restricted heads are
dominated by the law, their masses tend to one, and the canonical remainder
`law - head` has mass tending to zero.  No source/ownership identification is
asserted here.
-/

namespace VPSP.G2_3DisjointExhaustionTailVanishing20260919

open Filter MeasureTheory Set Topology

noncomputable section

theorem tendsto_restricted_head_mass_and_canonical_tail_zero
    {X : Type*} [MeasurableSpace X]
    {law : Measure X} [IsFiniteMeasure law]
    {piece : ℕ → Set X}
    (hdisj : Pairwise (Function.onFun Disjoint piece))
    (hmeas : ∀ i, MeasurableSet (piece i))
    (hexhaust : law (⋃ i, piece i) = law Set.univ)
    (hlaw_probability : law Set.univ = 1) :
    Tendsto
        (fun n => (law.restrict (⋃ i ∈ Finset.range n, piece i)) Set.univ)
        atTop (𝓝 (1 : ENNReal)) ∧
      Tendsto
        (fun n => (law - law.restrict (⋃ i ∈ Finset.range n, piece i)) Set.univ)
        atTop (𝓝 (0 : ENNReal)) := by
  let A : ℕ → Set X := fun n => ⋃ i ∈ Finset.range n, piece i
  have hAmeas : ∀ n, MeasurableSet (A n) := by
    intro n
    exact MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun hi => hmeas i
  have hhead_mass :
      Tendsto (fun n => (law.restrict (A n)) Set.univ) atTop
        (𝓝 (law Set.univ)) := by
    simpa [A, Measure.restrict_apply_univ] using
      (VPSP.G2_3CountableDisjointBLExhaustion20260919.tendsto_countable_disjoint_exhaustion_head_mass
        (law := law) (piece := piece) hdisj hmeas hexhaust)
  have hhead_one :
      Tendsto (fun n => (law.restrict (A n)) Set.univ) atTop
        (𝓝 (1 : ENNReal)) := by
    simpa [hlaw_probability] using hhead_mass
  have htail :=
    VPSP.G2_3HeadMassLimitTailVanishing20260919.tendsto_canonical_tail_mass_zero_of_head_mass_tendsto_one
      law (fun n => law.restrict (A n))
      (fun n => by infer_instance)
      (fun n => Measure.restrict_le_self)
      hlaw_probability hhead_one
  exact ⟨hhead_one, by simpa [A] using htail⟩

end
end VPSP.G2_3DisjointExhaustionTailVanishing20260919

#print axioms VPSP.G2_3DisjointExhaustionTailVanishing20260919.tendsto_restricted_head_mass_and_canonical_tail_zero
