import Research.NoiseSelectedRectification.N2ActualSelectedTailPriorMass20260926
import Research.NoiseSelectedRectification.N2RestrictedSublevelGaussianTail20260926
import Research.NoiseSelectedRectification.P2NSRSCanonicalComplementSuppression

/-! A summable physical owner charge on the actual cells is sufficient to
produce the same-tail sublevel constants required by the Gaussian shell
theorem. The local F-side coarea inequality remains an explicit premise. -/

namespace VPSP.N2SelectedCellSublevelChargeAssembly20260926

open Set MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2RestrictedSublevelGaussianTail20260926
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression

noncomputable section

theorem allocatedTail_inter_eq_iUnion_add
    {Ω : Type*} (cell : ℕ → Set Ω) (A : Set Ω) (N : ℕ) :
    allocatedTail cell N ∩ A = ⋃ k, cell (k + N) ∩ A := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn, hcell⟩ := mem_iUnion₂.mp hx.1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact mem_iUnion.mpr ⟨k, by simpa only [Nat.add_comm] using hcell, hx.2⟩
  · intro hx
    obtain ⟨k, hcell, hA⟩ := mem_iUnion.mp hx
    exact ⟨mem_iUnion₂.mpr ⟨k + N, Nat.le_add_left _ _, hcell⟩, hA⟩

theorem summableCharge_tail_tendsto_zero
    (charge : ℕ → ℝ≥0∞) (hfinite : (∑' n, charge n) ≠ ∞) :
    Tendsto (fun N => (∑' k, charge (k + N)).toReal) atTop (𝓝 (0 : ℝ)) := by
  have h := ENNReal.tendsto_sum_nat_add charge hfinite
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa only [ENNReal.toReal_zero, Function.comp_def] using hreal

/-- Countable subadditivity on exactly the selected initial-index tail.
Disjointness is unnecessary for this upper bound; it is needed elsewhere
for literal posterior reassembly. -/
theorem allocatedTail_sublevel_le_charge
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (rho : Ω → ℝ) (cell : ℕ → Set Ω)
    (charge : ℕ → ℝ≥0∞) (hfinite : (∑' n, charge n) ≠ ∞)
    {delta : ℝ} (q : ℕ)
    (hlocal : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      mu (cell n ∩ {x | rho x ≤ t}) ≤ charge n * ENNReal.ofReal (t ^ q))
    (N : ℕ) (t : ℝ) (ht : 0 < t) (htdelta : t ≤ delta / 2) :
    mu.real (allocatedTail cell N ∩ {x | rho x ≤ t}) ≤
      (∑' k, charge (k + N)).toReal * t ^ q := by
  have htailfin : (∑' k, charge (k + N)) ≠ ∞ := by
    have hle : (∑' k, charge (k + N)) ≤ ∑' n, charge n :=
      ENNReal.tsum_comp_le_tsum_of_injective
        (fun a b h => Nat.add_right_cancel h) charge
    exact ne_top_of_le_ne_top hfinite hle
  have hpowfin : ENNReal.ofReal (t ^ q) ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeasure : mu (allocatedTail cell N ∩ {x | rho x ≤ t}) ≤
      (∑' k, charge (k + N)) * ENNReal.ofReal (t ^ q) := by
    rw [allocatedTail_inter_eq_iUnion_add]
    calc
      mu (⋃ k, cell (k + N) ∩ {x | rho x ≤ t}) ≤
          ∑' k, mu (cell (k + N) ∩ {x | rho x ≤ t}) := measure_iUnion_le _
      _ ≤ ∑' k, charge (k + N) * ENNReal.ofReal (t ^ q) :=
        ENNReal.tsum_le_tsum (fun k => hlocal (k + N) t ht htdelta)
      _ = (∑' k, charge (k + N)) * ENNReal.ofReal (t ^ q) :=
        ENNReal.tsum_mul_right
  have hnonneg : 0 ≤ t ^ q := (pow_pos ht q).le
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top htailfin hpowfin) hmeasure
  simpa only [Measure.real, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hnonneg] using hreal

/-- The local physical coarea/sublevel charge plus one summable charge
produces the exact same-region eventual Gaussian likelihood tail. This
closes the countable assembly step, not the F-side local inequality. -/
theorem exists_eventual_gaussian_tail_of_cell_sublevel_charge
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (rho : Ω → ℝ) (hrho : Measurable rho) (hnonneg : ∀ x, 0 ≤ rho x)
    (cell : ℕ → Set Ω) (hcell : ∀ n, MeasurableSet (cell n))
    (charge : ℕ → ℝ≥0∞) (hfinite : (∑' n, charge n) ≠ ∞)
    {delta : ℝ} (hdelta : 0 < delta) (q : ℕ)
    (hlocal : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      mu (cell n ∩ {x | rho x ≤ t}) ≤ charge n * ENNReal.ofReal (t ^ q))
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in allocatedTail cell N, gaussianLikelihood rho epsilon x ∂mu) /
        epsilon ^ q < eta := by
  let C : ℕ → ℝ := fun N => (∑' k, charge (k + N)).toReal
  have hC : Tendsto C atTop (𝓝 0) :=
    summableCharge_tail_tendsto_zero charge hfinite
  apply exists_eventual_uniform_restricted_gaussian_tail mu rho hrho hnonneg
    (allocatedTail cell) (measurableSet_allocatedTail cell hcell)
    hdelta q C hC
  · intro N t ht htdelta
    exact allocatedTail_sublevel_le_charge mu rho cell charge hfinite q
      hlocal N t ht htdelta
  · exact heta

/-- Exact NSR-S selected-allocation caller. Its sole new geometric premise
is the per-cell physical residual-sublevel charge inequality; all cell
measurability, prior integration, and countable tail assembly are internal. -/
theorem exists_eventual_actualSelected_likelihood_tail_of_sublevel_charge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (charge : ℕ → ℝ≥0∞) (hfinite : (∑' n, charge n) ≠ ∞)
    {delta : ℝ} (hdelta : 0 < delta) (q : ℕ)
    (hlocal : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      mu (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
        {z | ‖data.residual z‖ ≤ t}) ≤ charge n * ENNReal.ofReal (t ^ q))
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in allocatedTail
          (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N,
          residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ q < eta := by
  have hrho : Measurable (fun z : NSRSAmbient d => ‖data.residual z‖) := by
    unfold NSRSFibreSkeleton.residual
    exact ((hclean.1.continuous.sub continuous_const).norm).measurable
  have h := exists_eventual_gaussian_tail_of_cell_sublevel_charge
    mu (fun z => ‖data.residual z‖) hrho (fun z => norm_nonneg _)
    (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
    (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
    charge hfinite hdelta q hlocal heta
  simpa only [gaussianLikelihood, residualGaussianLikelihood] using h

end
end VPSP.N2SelectedCellSublevelChargeAssembly20260926

#print axioms VPSP.N2SelectedCellSublevelChargeAssembly20260926.allocatedTail_sublevel_le_charge
#print axioms VPSP.N2SelectedCellSublevelChargeAssembly20260926.exists_eventual_gaussian_tail_of_cell_sublevel_charge
#print axioms VPSP.N2SelectedCellSublevelChargeAssembly20260926.exists_eventual_actualSelected_likelihood_tail_of_sublevel_charge
