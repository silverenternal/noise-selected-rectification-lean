import Research.NoiseSelectedRectification.N2SelectedCellOffFibreWeightedMajorant20260926

/-!
A common product frame can charge disjoint full-dimensional images only once.
Their tangent projections may overlap; no same-cell zero-section containment is
used. This is the countable integral step needed for a global affine frame.
-/

namespace VPSP.N2CommonFrameDisjointProductBudget20260926

open Set MeasureTheory
open VPSP.P2CompactCellGaussianScaling

noncomputable section

variable {A T : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

/-- Disjoint cells in one normal × tangent frame consume the product Gaussian
budget once, even if their tangent projections overlap. -/
theorem tsum_disjoint_curvedImage_gaussian_le_full_tangent_charge
    (C : ℕ → Set (A × T)) (hC : ∀ n, MeasurableSet (C n))
    (hdis : Pairwise (Function.onFun Disjoint C))
    (B : Set T) (_hB : MeasurableSet B)
    (G : T → ℝ) (hG : IntegrableOn G B volume)
    (hGnonneg : ∀ t, 0 ≤ G t)
    (hbase : (⋃ n, C n) ⊆ Set.univ ×ˢ B)
    (a0 : A) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' n, ∫ p in C n,
      Real.exp (-‖p.1 - a0‖ ^ 2 / (2 * epsilon ^ 2)) * G p.2
        ∂((volume : Measure A).prod volume)) ≤
      epsilon ^ Module.finrank ℝ A *
        (∫ a : A, Real.exp (-‖a‖ ^ 2 / 2)) * (∫ t in B, G t) := by
  let g : A → ℝ := fun a => Real.exp (-‖a - a0‖ ^ 2 / (2 * epsilon ^ 2))
  let H : A × T → ℝ := fun p => g p.1 * G p.2
  have hg : Integrable g volume := integrable_shiftedGaussian a0 hepsilon
  have hprod : IntegrableOn H (Set.univ ×ˢ B)
      ((volume : Measure A).prod volume) := by
    change Integrable (fun p : A × T => g p.1 * G p.2)
      ((volume.prod volume).restrict (Set.univ ×ˢ B))
    rw [← Measure.prod_restrict]
    exact (hg.integrableOn (s := Set.univ)).mul_prod hG
  have hunion : IntegrableOn H (⋃ n, C n)
      ((volume : Measure A).prod volume) := hprod.mono_set hbase
  have hreassemble := integral_iUnion hC hdis hunion
  have hsubset : (∫ p in ⋃ n, C n, H p
      ∂((volume : Measure A).prod volume)) ≤
      ∫ p in Set.univ ×ˢ B, H p
        ∂((volume : Measure A).prod volume) :=
    setIntegral_mono_set hprod
      (Filter.Eventually.of_forall (fun p =>
        mul_nonneg (Real.exp_nonneg _) (hGnonneg p.2)))
      (Filter.Eventually.of_forall hbase)
  have hfactor : (∫ p in Set.univ ×ˢ B, H p
      ∂((volume : Measure A).prod volume)) =
      (∫ a : A, g a) * (∫ t in B, G t) := by
    simpa only [setIntegral_univ] using
      (setIntegral_prod_mul g G Set.univ B
        (μ := (volume : Measure A)) (ν := (volume : Measure T)))
  calc
    (∑' n, ∫ p in C n,
      Real.exp (-‖p.1 - a0‖ ^ 2 / (2 * epsilon ^ 2)) * G p.2
        ∂((volume : Measure A).prod volume)) =
        ∫ p in ⋃ n, C n, H p ∂((volume : Measure A).prod volume) := by
          exact hreassemble.symm
    _ ≤ ∫ p in Set.univ ×ˢ B, H p
        ∂((volume : Measure A).prod volume) := hsubset
    _ = epsilon ^ Module.finrank ℝ A *
          (∫ a : A, Real.exp (-‖a‖ ^ 2 / 2)) * (∫ t in B, G t) := by
      rw [hfactor, integral_shiftedGaussian_eq_noise_pow a0 hepsilon]

/-- A family of cell-dependent nonnegative densities may be charged to one
common physical Gaussian envelope. This is the countable step after each
actual cell's inverse-COV density has been transported to the same frame. -/
theorem tsum_disjoint_curvedImage_density_le_full_tangent_charge
    (C : ℕ → Set (A × T)) (hC : ∀ n, MeasurableSet (C n))
    (hdis : Pairwise (Function.onFun Disjoint C))
    (B : Set T) (hB : MeasurableSet B)
    (G : T → ℝ) (hG : IntegrableOn G B volume)
    (hGnonneg : ∀ t, 0 ≤ G t)
    (hbase : (⋃ n, C n) ⊆ Set.univ ×ˢ B)
    (F : ℕ → A × T → ℝ)
    (hFint : ∀ n, IntegrableOn (F n) (C n) ((volume : Measure A).prod volume))
    (hFnonneg : ∀ n p, 0 ≤ F n p)
    (a0 : A) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hdom : ∀ n p, p ∈ C n → F n p ≤
      Real.exp (-‖p.1 - a0‖ ^ 2 / (2 * epsilon ^ 2)) * G p.2) :
    (∑' n, ∫ p in C n, F n p ∂((volume : Measure A).prod volume)) ≤
      epsilon ^ Module.finrank ℝ A *
        (∫ a : A, Real.exp (-‖a‖ ^ 2 / 2)) * (∫ t in B, G t) := by
  let g : A → ℝ := fun a => Real.exp (-‖a - a0‖ ^ 2 / (2 * epsilon ^ 2))
  let H : A × T → ℝ := fun p => g p.1 * G p.2
  have hg : Integrable g volume := integrable_shiftedGaussian a0 hepsilon
  have hprod : IntegrableOn H (Set.univ ×ˢ B)
      ((volume : Measure A).prod volume) := by
    change Integrable (fun p : A × T => g p.1 * G p.2)
      ((volume.prod volume).restrict (Set.univ ×ˢ B))
    rw [← Measure.prod_restrict]
    exact (hg.integrableOn (s := Set.univ)).mul_prod hG
  have hcellInt (n : ℕ) : IntegrableOn H (C n)
      ((volume : Measure A).prod volume) :=
    hprod.mono_set (fun p hp => hbase (Set.mem_iUnion.mpr ⟨n, hp⟩))
  have hcellLe (n : ℕ) :
      (∫ p in C n, F n p ∂((volume : Measure A).prod volume)) ≤
      (∫ p in C n, H p ∂((volume : Measure A).prod volume)) :=
    setIntegral_mono_on (hFint n) (hcellInt n) (hC n) (hdom n)
  have hcellNonneg (n : ℕ) :
      0 ≤ (∫ p in C n, F n p ∂((volume : Measure A).prod volume)) :=
    integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun p => hFnonneg n p))
  have hHsum : Summable (fun n =>
      ∫ p in C n, H p ∂((volume : Measure A).prod volume)) :=
    (hasSum_integral_iUnion hC hdis (hprod.mono_set hbase)).summable
  have hFsum : Summable (fun n =>
      ∫ p in C n, F n p ∂((volume : Measure A).prod volume)) :=
    Summable.of_nonneg_of_le hcellNonneg hcellLe hHsum
  have htsum := hFsum.tsum_le_tsum hcellLe hHsum
  exact htsum.trans
    (tsum_disjoint_curvedImage_gaussian_le_full_tangent_charge
      C hC hdis B hB G hG hGnonneg hbase a0 hepsilon)

end
end VPSP.N2CommonFrameDisjointProductBudget20260926

#print axioms VPSP.N2CommonFrameDisjointProductBudget20260926.tsum_disjoint_curvedImage_gaussian_le_full_tangent_charge
#print axioms VPSP.N2CommonFrameDisjointProductBudget20260926.tsum_disjoint_curvedImage_density_le_full_tangent_charge
