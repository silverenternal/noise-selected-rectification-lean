import Research.NoiseSelectedRectification.N2N3RouteACommonMajorant20260926
import Research.NoiseSelectedRectification.P2N3CertifiedPhysicalBLAssembly20260926

/-!
# Route-A conditional final certified-posterior theorem

This is a certificate-relative conjunction: the certificate produces a
parameter-uniform physical finite head, while an independent caller-supplied
comparison tail and fixed-cell limits produce bounded-Lipschitz convergence.
The physical head is not used in the BL branch. The missing physical-tail to
posterior comparison is recorded in the Route-A dependency audit. No
Hausdorff/coarea identification or generic NSR-S transport is claimed.
-/
namespace VPSP.P2N3RouteAFinalCertifiedPosteriorTheorem20260926

open Set MeasureTheory Filter Topology
open scoped ENNReal BigOperators
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N2N3RouteACommonMajorant20260926
open VPSP.P2N3CertifiedPhysicalBLAssembly20260926
open VPSP.P2N3CommonCellObservableBLAssembly20260926

noncomputable section

/-- Conditional Route-A conjunction. The physical finite-head and BL branches
are independent; this theorem does not derive the BL comparison tail from the
physical majorant. -/
theorem routeA_conditional_final_certified_posterior
    {Source X : Type*} [MeasurableSpace Source]
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (μ : Measure Source)
    {A : Type*}
    (f : ℕ → Source → X)
    (ν : A → ℕ → Measure X)
    (C : ℝ≥0∞)
    (hf : ∀ i, MeasurableEmbedding (f i))
    (hν : ∀ a i, ν a i ≤ C • Measure.map (f i) μ)
    (cell : ℕ → Set Source)
    (E : A → ℕ → Set Source)
    (hE : ∀ a i, E a i ⊆ cell i)
    (hs : ∀ a i, MeasurableSet (E a i))
    (majorant : ℕ → Source → ℝ≥0∞)
    (hfinite : (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cell i)) ≠ ∞)
    (q₁ q₂ q₃ : A → ℕ → X → ℝ≥0∞)
    (hq₁ : ∀ a i, Measurable (q₁ a i))
    (hq₂ : ∀ a i, Measurable (q₂ a i))
    (hq₃ : ∀ a i, Measurable (q₃ a i))
    (hdom₁ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), q₁ a i (f i x) ≤ majorant i x)
    (hdom₂ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), q₂ a i (f i x) ≤ majorant i x)
    (hdom₃ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), q₃ a i (f i x) ≤ majorant i x)
    (hC : C ≠ ∞)
    {δ : ℝ≥0∞} (hδ : 0 < δ)
    (law : ℝ → Measure X) (limitLaw : Measure X)
    (cellValue : (X → ℝ) → ℕ → ℝ → ℝ)
    (cellLimit : (X → ℝ) → ℕ → ℝ)
    (hcell : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (cellValue test i) (𝓝[>] (0 : ℝ)) (𝓝 (cellLimit test i)))
    (htail : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ ε : ℝ, 0 < ε →
      ∃ head : Finset ℕ,
        (∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
          dist (∫ x, test x ∂law e)
            (head.sum (fun i => cellValue test i e)) < ε) ∧
        dist (∫ x, test x ∂limitLaw)
          (head.sum (fun i => cellLimit test i)) < ε) :
    (∃ head : Finset ℕ, ∀ a,
      (∑' i : {i // i ∉ head},
        ((
        (∫⁻ y, q₁ a (i : ℕ) y ∂(ν a (i : ℕ)).restrict (f (i : ℕ) '' E a (i : ℕ))) +
          (∫⁻ y, q₂ a (i : ℕ) y ∂(ν a (i : ℕ)).restrict (f (i : ℕ) '' E a (i : ℕ))) +
          (∫⁻ y, q₃ a (i : ℕ) y ∂(ν a (i : ℕ)).restrict (f (i : ℕ) '' E a (i : ℕ)))))) < δ) ∧
      BoundedLipschitzConverges law limitLaw := by
  have hhead := exists_finset_uniform_physical_triple_tail_lt_of_common_majorant
      (μ := μ) (f := f) (cell := cell) (E := E) (ν := ν) (C := C)
      (majorant := majorant) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
      hf hfinite hC hE hν hs hq₁ hq₂ hq₃ hdom₁ hdom₂ hdom₃ hδ
  have hbl := boundedLipschitzConverges_of_common_cell_observable_tail
      law limitLaw cellValue cellLimit hcell htail
  refine ⟨?_, hbl⟩
  simpa using hhead

end
end VPSP.P2N3RouteAFinalCertifiedPosteriorTheorem20260926

#print axioms VPSP.P2N3RouteAFinalCertifiedPosteriorTheorem20260926.routeA_conditional_final_certified_posterior
