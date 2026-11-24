import Research.NoiseSelectedRectification.N2PhysicalDensityMajorantTransfer20260926
import Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant

/-!
# Finite-head consumer for bounded physical densities

A source-side finite majorant budget can be consumed by a physical density
provided the density is explicitly bounded on every parameter-dependent cell.
The resulting head is uniform in the parameter.  This is a caller theorem:
no Hausdorff/coarea identification or chart transport is inferred.
-/
namespace VPSP.N2PhysicalDensityTailConsumer20260926

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

variable {X ι A : Type*} [MeasurableSpace X]
variable {μ : Measure X}

/-- A finite source majorant budget yields one uniform finite head for physical
`withDensity` cell masses.  The density `w` is common to all cells and is
bounded by `C` only on each restricted cell; all measurability and source
majorant certificates remain caller hypotheses. -/
theorem exists_finset_uniform_physical_density_tail_lt
    {cell : ι → Set X} {E : A → ι → Set X}
    {w : X → ℝ≥0∞} {g : A → ι → X → ℝ≥0∞} {M : ι → X → ℝ≥0∞} {C : ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, M i x ∂μ.restrict (cell i)) ≠ ∞)
    (hE : ∀ a i, E a i ⊆ cell i)
    (hw : ∀ a i, AEMeasurable w (μ.restrict (E a i)))
    (hg : ∀ a i, AEMeasurable (g a i) (μ.restrict (E a i)))
    (_hM : ∀ i, AEMeasurable (M i) (μ.restrict (cell i)))
    (hC : C ≠ ∞)
    (hwd : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), w x ≤ C)
    (hgm : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), g a i x ≤ M i x)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ a,
      (∑' i : {i // i ∉ head},
        ∫⁻ x, g a i x ∂((μ.restrict (E a i)).withDensity w)) < δ := by
  let p : A → ι → X → ℝ≥0∞ := fun a i x => w x * g a i x
  let CM : ι → X → ℝ≥0∞ := fun i x => C * M i x
  have hfiniteC : (∑' i, ∫⁻ x, C * M i x ∂μ.restrict (cell i)) ≠ ∞ := by
    rw [show (∑' i, ∫⁻ x, C * M i x ∂μ.restrict (cell i)) =
      C * (∑' i, ∫⁻ x, M i x ∂μ.restrict (cell i)) by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro i
        exact (lintegral_const_mul' (μ := μ.restrict (cell i)) C (M i) hC)]
    exact ENNReal.mul_ne_top hC hfinite
  have hpdom : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i),
      p a i x ≤ C * M i x := by
    intro a i
    filter_upwards [hwd a i, hgm a i] with x hwx hgx
    exact mul_le_mul hwx hgx (by positivity) (by positivity)
  obtain ⟨head, htail⟩ :=
    P2NSRSPhysicalMajorant.exists_finset_uniform_restricted_tail_lt
      (cell := cell) (E := E) (majorant := fun i x => C * M i x)
      (f := p) hfiniteC hE hpdom hδ
  refine ⟨head, fun a => ?_⟩
  have hsum :
      (∑' i : {i // i ∉ head},
        ∫⁻ x, p a (i : ι) x ∂μ.restrict (E a (i : ι))) < δ := htail a
  calc
    (∑' i : {i // i ∉ head},
        ∫⁻ x, g a (i : ι) x ∂((μ.restrict (E a (i : ι))).withDensity w)) =
      ∑' i : {i // i ∉ head},
        ∫⁻ x, p a (i : ι) x ∂μ.restrict (E a (i : ι)) := by
          apply tsum_congr
          intro i
          rw [lintegral_withDensity_eq_lintegral_mul₀
            (hw a (i : ι)) (hg a (i : ι))]
          rfl
    _ < δ := hsum

end
end VPSP.N2PhysicalDensityTailConsumer20260926

#print axioms VPSP.N2PhysicalDensityTailConsumer20260926.exists_finset_uniform_physical_density_tail_lt
