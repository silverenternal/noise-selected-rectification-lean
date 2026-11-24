import Research.NoiseSelectedRectification.P2N3CommonCellObservableBLAssembly20260926
import Research.NoiseSelectedRectification.N2PhysicalImageIntegralDomination20260926

/-!
# Route-A certified physical BL assembly

This is the explicit caller interface for the shortest certified-transport
route.  A family of target cell measures is required to be dominated by one
pushforward certificate `νᵢ ≤ C • map fᵢ μ`; the certificate is consumed to
obtain every cell's quantitative physical integral bound.  The resulting
bounded-Lipschitz convergence still requires the finite-cell limits and one
common tail estimate as caller data.  In particular, this theorem does not
identify Hausdorff/coarea measure or manufacture the tail from NSR geometry.
-/
namespace VPSP.P2N3CertifiedPhysicalBLAssembly20260926

open Set MeasureTheory Filter Topology
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N2PhysicalImageIntegralDomination20260926
open VPSP.P2N3CommonCellObservableBLAssembly20260926

noncomputable section

theorem certified_physical_image_bounds_and_boundedLipschitzConvergence
    {Source X : Type*} [MeasurableSpace Source]
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (μ : Measure Source)
    (f : ℕ → Source → X)
    (ν : ℕ → Measure X)
    (C : ENNReal)
    (hf : ∀ i, MeasurableEmbedding (f i))
    (hν : ∀ i, ν i ≤ C • Measure.map (f i) μ)
    (s : ℕ → Set Source)
    (hs : ∀ i, MeasurableSet (s i))
    (observable : (X → ℝ) → X → ENNReal)
    (hobs : ∀ test, IsUnitBoundedLipschitz test →
      Measurable (observable test))
    (law : ℝ → Measure X) (limitLaw : Measure X)
    (cell : (X → ℝ) → ℕ → ℝ → ℝ)
    (cellLimit : (X → ℝ) → ℕ → ℝ)
    (hcell : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (cell test i) (𝓝[>] (0 : ℝ)) (𝓝 (cellLimit test i)))
    (htail : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ ε : ℝ, 0 < ε →
      ∃ head : Finset ℕ,
        (∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
          dist (∫ x, test x ∂law e)
            (head.sum (fun i => cell test i e)) < ε) ∧
        dist (∫ x, test x ∂limitLaw)
          (head.sum (fun i => cellLimit test i)) < ε) :
    (∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ i : ℕ,
      (∫⁻ y, observable test y ∂((ν i).restrict (f i '' s i))) ≤
        C * (∫⁻ x, observable test (f i x) ∂(μ.restrict (s i)))) ∧
      BoundedLipschitzConverges law limitLaw := by
  constructor
  · intro test htest i
    exact lintegral_image_le_const_mul_pullback (f i) (hf i) μ (ν i) C
      (hν i) (hs i) (hobs test htest)
  · exact boundedLipschitzConverges_of_common_cell_observable_tail
      law limitLaw cell cellLimit hcell htail

end
end VPSP.P2N3CertifiedPhysicalBLAssembly20260926

#print axioms VPSP.P2N3CertifiedPhysicalBLAssembly20260926.certified_physical_image_bounds_and_boundedLipschitzConvergence
