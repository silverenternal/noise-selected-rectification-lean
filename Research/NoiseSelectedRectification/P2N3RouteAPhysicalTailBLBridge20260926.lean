import Research.NoiseSelectedRectification.P2N3CommonCellObservableBLAssembly20260926
import Research.NoiseSelectedRectification.N2N3RouteACommonMajorant20260926

/-!
The minimal real-valued bridge from a common physical ENNReal tail to the
bounded-Lipschitz assembly. The two error comparisons below must be proved
from literal posterior/physical-cell identification in an NSR application.
-/
namespace VPSP.P2N3RouteAPhysicalTailBLBridge20260926

open Filter MeasureTheory Topology
open scoped ENNReal BigOperators
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2N3CommonCellObservableBLAssembly20260926
open VPSP.N2N3RouteACommonMajorant20260926

noncomputable section

theorem boundedLipschitzConverges_of_physical_tail_comparisons
    {X A : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : ℝ → Measure X) (limitLaw : Measure X)
    (cell : (X → ℝ) → ℕ → ℝ → ℝ)
    (cellLimit : (X → ℝ) → ℕ → ℝ)
    (physicalTail : Finset ℕ → A → ℝ≥0∞)
    (aOf : ℝ → A) (a₀ : A)
    (hhead : ∀ {δ : ℝ≥0∞}, 0 < δ →
      ∃ head : Finset ℕ, ∀ a, physicalTail head a < δ)
    (hcell : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (cell test i) (𝓝[>] (0 : ℝ)) (𝓝 (cellLimit test i)))
    (hlaw : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      ∀ head : Finset ℕ,
        ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
          dist (∫ x, test x ∂law e)
            (head.sum (fun i => cell test i e)) ≤
              (physicalTail head (aOf e)).toReal)
    (hlimit : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      ∀ head : Finset ℕ,
        dist (∫ x, test x ∂limitLaw)
          (head.sum (fun i => cellLimit test i)) ≤
            (physicalTail head a₀).toReal) :
    BoundedLipschitzConverges law limitLaw := by
  apply boundedLipschitzConverges_of_common_cell_observable_tail
    law limitLaw cell cellLimit hcell
  intro test htest ε hε
  obtain ⟨head, htail⟩ := hhead (ENNReal.ofReal_pos.mpr hε)
  have hreal (a : A) : (physicalTail head a).toReal < ε := by
    have htop : physicalTail head a ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_lt (htail a))
    have h := (ENNReal.toReal_lt_toReal htop ENNReal.ofReal_ne_top).mpr (htail a)
    simpa [ENNReal.toReal_ofReal hε.le] using h
  refine ⟨head, ?_, lt_of_le_of_lt (hlimit test htest head) (hreal a₀)⟩
  filter_upwards [hlaw test htest head] with e he
  exact lt_of_le_of_lt he (hreal (aOf e))

/-- Instantiates the abstract bridge with the certified physical triple tail.
The two error-comparison premises are the exact remaining physical-to-law
identification obligations; the transport/majorant data are now consumed by
the BL conclusion through one common finite head. -/
theorem boundedLipschitzConverges_of_routeA_certified_triple_tail
    {Source X A : Type*} [MeasurableSpace Source]
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (μ : Measure Source) (f : ℕ → Source → X)
    (ν : A → ℕ → Measure X) (C : ℝ≥0∞)
    (hf : ∀ i, MeasurableEmbedding (f i))
    (hν : ∀ a i, ν a i ≤ C • Measure.map (f i) μ)
    (cellSet : ℕ → Set Source) (E : A → ℕ → Set Source)
    (hE : ∀ a i, E a i ⊆ cellSet i)
    (hs : ∀ a i, MeasurableSet (E a i))
    (majorant : ℕ → Source → ℝ≥0∞)
    (hfinite : (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cellSet i)) ≠ ∞)
    (q₁ q₂ q₃ : A → ℕ → X → ℝ≥0∞)
    (hq₁ : ∀ a i, Measurable (q₁ a i))
    (hq₂ : ∀ a i, Measurable (q₂ a i))
    (hq₃ : ∀ a i, Measurable (q₃ a i))
    (hdom₁ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), q₁ a i (f i x) ≤ majorant i x)
    (hdom₂ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), q₂ a i (f i x) ≤ majorant i x)
    (hdom₃ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), q₃ a i (f i x) ≤ majorant i x)
    (hC : C ≠ ∞)
    (law : ℝ → Measure X) (limitLaw : Measure X)
    (cellValue : (X → ℝ) → ℕ → ℝ → ℝ)
    (cellLimit : (X → ℝ) → ℕ → ℝ)
    (aOf : ℝ → A) (a₀ : A)
    (hcell : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (cellValue test i) (𝓝[>] (0 : ℝ)) (𝓝 (cellLimit test i)))
    (hlaw : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      ∀ head : Finset ℕ,
        ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
          dist (∫ x, test x ∂law e)
            (head.sum (fun i => cellValue test i e)) ≤
            (∑' i : {i // i ∉ head},
              ((∫⁻ y, q₁ (aOf e) (i : ℕ) y ∂(ν (aOf e) (i : ℕ)).restrict
                  (f (i : ℕ) '' E (aOf e) (i : ℕ))) +
               (∫⁻ y, q₂ (aOf e) (i : ℕ) y ∂(ν (aOf e) (i : ℕ)).restrict
                  (f (i : ℕ) '' E (aOf e) (i : ℕ))) +
               (∫⁻ y, q₃ (aOf e) (i : ℕ) y ∂(ν (aOf e) (i : ℕ)).restrict
                  (f (i : ℕ) '' E (aOf e) (i : ℕ))))).toReal)
    (hlimit : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      ∀ head : Finset ℕ,
        dist (∫ x, test x ∂limitLaw)
          (head.sum (fun i => cellLimit test i)) ≤
            (∑' i : {i // i ∉ head},
              ((∫⁻ y, q₁ a₀ (i : ℕ) y ∂(ν a₀ (i : ℕ)).restrict
                  (f (i : ℕ) '' E a₀ (i : ℕ))) +
               (∫⁻ y, q₂ a₀ (i : ℕ) y ∂(ν a₀ (i : ℕ)).restrict
                  (f (i : ℕ) '' E a₀ (i : ℕ))) +
               (∫⁻ y, q₃ a₀ (i : ℕ) y ∂(ν a₀ (i : ℕ)).restrict
                  (f (i : ℕ) '' E a₀ (i : ℕ))))).toReal) :
    BoundedLipschitzConverges law limitLaw := by
  let tail : Finset ℕ → A → ℝ≥0∞ := fun head a =>
    ∑' i : {i // i ∉ head},
      ((∫⁻ y, q₁ a (i : ℕ) y ∂(ν a (i : ℕ)).restrict (f (i : ℕ) '' E a (i : ℕ))) +
       (∫⁻ y, q₂ a (i : ℕ) y ∂(ν a (i : ℕ)).restrict (f (i : ℕ) '' E a (i : ℕ))) +
       (∫⁻ y, q₃ a (i : ℕ) y ∂(ν a (i : ℕ)).restrict (f (i : ℕ) '' E a (i : ℕ))))
  have hhead : ∀ {δ : ℝ≥0∞}, 0 < δ → ∃ head : Finset ℕ, ∀ a, tail head a < δ := by
    intro δ hδ
    simpa [tail] using
      (exists_finset_uniform_physical_triple_tail_lt_of_common_majorant
        (μ := μ) (f := f) (cell := cellSet) (E := E) (ν := ν)
        (C := C) (majorant := majorant) (q₁ := q₁) (q₂ := q₂)
        (q₃ := q₃) hf hfinite hC hE hν hs hq₁ hq₂ hq₃
        hdom₁ hdom₂ hdom₃ hδ)
  exact boundedLipschitzConverges_of_physical_tail_comparisons
    law limitLaw cellValue cellLimit tail aOf a₀ hhead hcell
    (by simpa [tail] using hlaw) (by simpa [tail] using hlimit)

end
end VPSP.P2N3RouteAPhysicalTailBLBridge20260926

#print axioms VPSP.P2N3RouteAPhysicalTailBLBridge20260926.boundedLipschitzConverges_of_physical_tail_comparisons
#print axioms VPSP.P2N3RouteAPhysicalTailBLBridge20260926.boundedLipschitzConverges_of_routeA_certified_triple_tail
