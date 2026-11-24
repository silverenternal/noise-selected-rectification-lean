import Research.NoiseSelectedRectification.G2_3DisjointRestrictedHeadDomination20260919
import Research.NoiseSelectedRectification.G2_3RestrictedSequenceBLObservable20260919

/-!
# G2-3 finite disjoint allocation BL composition

This file composes the finite pairwise-disjoint restriction domination atom
with the sequence BL observable reassembly atom.  A finite family of
measurable disjoint pieces is first reassembled as the restriction to its
union; vanishing mass of the complementary region then gives convergence of
every fixed unit bounded-Lipschitz observable.  No identification of these
pieces with an NSR-S allocation is assumed.
-/

namespace VPSP.G2_3FiniteDisjointBLComposition20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

theorem finite_disjoint_sum_eq_union_restriction
    {X : Type*} [MeasurableSpace X]
    {ι : Type*} [DecidableEq ι]
    (law : Measure X) (K : Finset ι) (piece : ι → Set X)
    (hdisj : ∀ ⦃i⦄, i ∈ K → ∀ ⦃j⦄, j ∈ K → i ≠ j →
      Disjoint (piece i) (piece j))
    (hmeas : ∀ i, i ∈ K → MeasurableSet (piece i)) :
    Measure.sum (fun i : K => law.restrict (piece i.1)) =
      law.restrict (⋃ i : K, piece i.1) := by
  symm
  apply Measure.restrict_iUnion
  · intro i j hij
    exact hdisj i.2 j.2 (by
      intro heq
      exact hij (Subtype.ext heq))
  · intro i
    exact hmeas i.1 i.2

theorem tendsto_finite_disjoint_piece_observable_difference
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι]
    (law : Measure X) [IsFiniteMeasure law]
    (K : ℕ → Finset ι) (piece : ℕ → ι → Set X)
    (hdisj : ∀ n, ∀ ⦃i⦄, i ∈ K n → ∀ ⦃j⦄, j ∈ K n → i ≠ j →
      Disjoint (piece n i) (piece n j))
    (hmeas : ∀ n i, i ∈ K n → MeasurableSet (piece n i))
    (htailMass_zero : Tendsto (fun n =>
      (law.restrict ((⋃ i : K n, piece n i.1)ᶜ)).real Set.univ)
      atTop (𝓝 0))
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test) :
    Tendsto (fun n =>
      (∫ x, test x ∂law) -
        (∫ x, test x ∂(Measure.sum
          (fun i : K n => law.restrict (piece n i.1)))))
      atTop (𝓝 0) := by
  let A : ℕ → Set X := fun n => ⋃ i : K n, piece n i.1
  have hA : ∀ n, MeasurableSet (A n) := by
    intro n
    exact MeasurableSet.iUnion (fun i => hmeas n i.1 i.2)
  have hsum : ∀ n, Measure.sum
      (fun i : K n => law.restrict (piece n i.1)) = law.restrict (A n) := by
    intro n
    dsimp [A]
    exact finite_disjoint_sum_eq_union_restriction law (K n) (piece n)
      (hdisj n) (hmeas n)
  have hconv :=
    VPSP.G2_3RestrictedSequenceBLObservable20260919.tendsto_restricted_sequence_observable_difference
      (law := law) (A := A) hA test htest htailMass_zero
  simpa only [hsum] using hconv

end
end VPSP.G2_3FiniteDisjointBLComposition20260919

#print axioms VPSP.G2_3FiniteDisjointBLComposition20260919.finite_disjoint_sum_eq_union_restriction
#print axioms VPSP.G2_3FiniteDisjointBLComposition20260919.tendsto_finite_disjoint_piece_observable_difference
