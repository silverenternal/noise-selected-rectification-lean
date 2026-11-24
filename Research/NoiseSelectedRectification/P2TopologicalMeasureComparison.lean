import Research.NoiseSelectedRectification.P2LocalMeasureComparison
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Local measure comparison on a fixed measurable domain, with a derived
countable cover. See `todo/N1_TOPOLOGICAL_MEASURE_COMPARISON_BLUEPRINT_20260913.md`. -/
namespace VPSP.P2TopologicalMeasureComparison
open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem measure_le_mul_of_local_comparison
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} {S : Set X} (hS : MeasurableSet S) {c : ℝ≥0∞}
    (hlocal : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ B : Set X, MeasurableSet B → B ⊆ S ∩ U → μ B ≤ c * ν B) :
    μ S ≤ c * ν S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  letI : Nonempty S := hne.to_subtype
  choose U hU hxU hcomp using (fun x : S => hlocal x x.property)
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U hU (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  apply VPSP.P2LocalMeasureComparison.measure_le_smul_of_countable_measurable_cover
    hS (fun n => S ∩ U (f n)) (fun n => hS.inter (hU (f n)).measurableSet)
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hf hx)
    exact mem_iUnion.mpr ⟨n, hx, hn⟩
  · intro n B hB hsub
    exact hcomp (f n) B hB hsub

/-- Local comparisons with distortion tending to one imply equality on the
fixed domain. Infinite measure values are allowed. -/
theorem measure_eq_of_local_comparison_tendsto_one
    {X A : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} {S : Set X} (hS : MeasurableSet S)
    {l : Filter A} [NeBot l] {c d : A → ℝ≥0∞}
    (hc : Tendsto c l (𝓝 1)) (hd : Tendsto d l (𝓝 1))
    (hupper : ∀ᶠ a in l, ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ B : Set X, MeasurableSet B → B ⊆ S ∩ U → μ B ≤ c a * ν B)
    (hlower : ∀ᶠ a in l, ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ B : Set X, MeasurableSet B → B ⊆ S ∩ U → ν B ≤ d a * μ B) :
    μ S = ν S := by
  have hμν : ∀ᶠ a in l, μ S ≤ c a * ν S :=
    hupper.mono fun _ h => measure_le_mul_of_local_comparison hS h
  have hνμ : ∀ᶠ a in l, ν S ≤ d a * μ S :=
    hlower.mono fun _ h => measure_le_mul_of_local_comparison hS h
  have hcν : Tendsto (fun a => c a * ν S) l (𝓝 (ν S)) := by
    simpa using ENNReal.Tendsto.mul_const hc (Or.inl (one_ne_zero : (1 : ℝ≥0∞) ≠ 0))
  have hdμ : Tendsto (fun a => d a * μ S) l (𝓝 (μ S)) := by
    simpa using ENNReal.Tendsto.mul_const hd (Or.inl (one_ne_zero : (1 : ℝ≥0∞) ≠ 0))
  exact le_antisymm (ge_of_tendsto hcν hμν) (ge_of_tendsto hdμ hνμ)

end VPSP.P2TopologicalMeasureComparison

#print axioms VPSP.P2TopologicalMeasureComparison.measure_le_mul_of_local_comparison
#print axioms VPSP.P2TopologicalMeasureComparison.measure_eq_of_local_comparison_tendsto_one
