import Research.NoiseSelectedRectification.G2_3FiniteDisjointBLComposition20260919
import Research.NoiseSelectedRectification.G2_3DisjointExhaustionTailVanishing20260919
import Research.NoiseSelectedRectification.G2_3ActualRestrictedHeadTail20260919

/-!
# G2-3 countable disjoint finite truncation BL convergence

A countable measurable pairwise-disjoint family exhausting a probability law
has finite truncations whose restricted-sum integrals converge for every fixed
unit bounded-Lipschitz observable.  This is a measure-level theorem: the
allocation pieces are abstract measurable sets and no NSR-S ownership is
claimed.
-/
namespace VPSP.G2_3CountableDisjointFiniteBLConvergence20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

theorem tendsto_countable_disjoint_finite_restricted_sum_observable_difference
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {law : Measure X} [IsFiniteMeasure law]
    {piece : ℕ → Set X}
    (hdisj : Pairwise (Function.onFun Disjoint piece))
    (hmeas : ∀ i, MeasurableSet (piece i))
    (hexhaust : law (⋃ i, piece i) = law Set.univ)
    (hlaw_probability : law Set.univ = 1)
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test) :
    Tendsto (fun n =>
      (∫ x, test x ∂law) -
        (∫ x, test x ∂(Measure.sum
          (fun i : (Finset.range n) => law.restrict (piece i.1)))))
      atTop (𝓝 0) := by
  let A : ℕ → Set X := fun n => ⋃ i ∈ Finset.range n, piece i
  have hAmeas : ∀ n, MeasurableSet (A n) := by
    intro n
    exact MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => hmeas i
  have htailENN : Tendsto
      (fun n => (law.restrict (A n)ᶜ) Set.univ) atTop (𝓝 (0 : ENNReal)) := by
    have hcanon :=
      (VPSP.G2_3DisjointExhaustionTailVanishing20260919.tendsto_restricted_head_mass_and_canonical_tail_zero
        (law := law) (piece := piece) hdisj hmeas hexhaust hlaw_probability).2
    have heq : ∀ n, (law.restrict (A n)ᶜ) Set.univ =
        (law - law.restrict (A n)) Set.univ := by
      intro n
      have hcomp :=
        VPSP.G2_3ActualRestrictedHeadTail20260919.restricted_head_tail_mass_identity
          law (A n) (hAmeas n)
      have hsub : (law - law.restrict (A n)) Set.univ =
          law Set.univ - (law.restrict (A n)) Set.univ := by
        rw [MeasureTheory.Measure.sub_apply MeasurableSet.univ
          (Measure.restrict_le_self)]
      exact hcomp.trans hsub.symm
    have hcanonA : Tendsto (fun n => (law - law.restrict (A n)) Set.univ)
        atTop (𝓝 (0 : ENNReal)) := by
      change Tendsto (fun n => (law - law.restrict
        (⋃ i ∈ Finset.range n, piece i)) Set.univ) atTop (𝓝 (0 : ENNReal))
      exact hcanon
    apply hcanonA.congr'
    filter_upwards [] with n
    exact (heq n).symm
  have htailReal : Tendsto
      (fun n => (law.restrict (A n)ᶜ).real Set.univ) atTop (𝓝 (0 : ℝ)) := by
    have hto := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp htailENN
    change Tendsto (fun n => ENNReal.toReal ((law.restrict (A n)ᶜ) Set.univ)) atTop (𝓝 (0 : ℝ))
    exact hto
  have hconv :=
    VPSP.G2_3FiniteDisjointBLComposition20260919.tendsto_finite_disjoint_piece_observable_difference
      (law := law)
      (K := fun n => Finset.range n)
      (piece := fun _ i => piece i)
      (hdisj := by
        intro n i hi j hj hij
        exact hdisj hij)
      (hmeas := by
        intro n i hi
        exact hmeas i)
      (htailMass_zero := by
        have hset : ∀ n, (⋃ i : Finset.range n, piece i.1) = A n := by
          intro n
          ext x
          simp [A]
        simpa [hset] using htailReal)
      test htest
  simpa using hconv

end
end VPSP.G2_3CountableDisjointFiniteBLConvergence20260919

#print axioms VPSP.G2_3CountableDisjointFiniteBLConvergence20260919.tendsto_countable_disjoint_finite_restricted_sum_observable_difference
