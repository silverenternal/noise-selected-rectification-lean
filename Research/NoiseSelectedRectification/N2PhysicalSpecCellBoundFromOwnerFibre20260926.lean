import Research.NoiseSelectedRectification.N2PhysicalSpecCellBoundFromDomination20260926

/-!
# N2 owner-fibre cellBound consumer

This combines normalized ENNReal domination with a repeated-label fibre budget.
It removes the per-cell `Spec.cellBound` premise once the physical caller has
already supplied the fibrewise owner budget.  It does not produce the physical
measure transport or the a.e. domination itself.
-/
namespace VPSP.N2PhysicalSpecCellBoundFromOwnerFibre20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.N2PhysicalSpecCellBoundFromDomination20260926

noncomputable section

/-- A fibrewise owner budget yields one owner mass bound for every cell. -/
theorem cell_integral_le_owner_of_fibre_budget
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {E : ℕ → Set X} {G : ℕ → X → ℝ≥0∞}
    {label : ℕ → ι} {ownerMass : ι → ℝ≥0∞}
    (hfibre : ∀ alpha,
      (∑' b : (label ⁻¹' ({alpha} : Set ι)),
        ∫⁻ x, G b x ∂μ.restrict (E b)) ≤ ownerMass alpha) (n : ℕ) :
    (∫⁻ x, G n x ∂μ.restrict (E n)) ≤ ownerMass (label n) := by
  calc
    (∫⁻ x, G n x ∂μ.restrict (E n)) ≤
        ∑' b : (label ⁻¹' ({label n} : Set ι)),
          ∫⁻ x, G b x ∂μ.restrict (E b) := by
      exact ENNReal.le_tsum (⟨n, by simp⟩ : (label ⁻¹' ({label n} : Set ι)))
    _ ≤ ownerMass (label n) := hfibre (label n)

/-- The direct per-cell `Spec.cellBound` consequence of normalized domination
and a repeated-label owner-fibre budget. -/
theorem cellBound_of_normalized_domination_and_fibre_budget
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {E : ℕ → Set X} {g : ℝ → X → ℝ≥0∞}
    {G : ℕ → X → ℝ≥0∞}
    {label : ℕ → ι} {ownerMass : ι → ℝ≥0∞} {c : ℝ → ℝ≥0∞}
    (hc0 : ∀ ε, 0 < ε → ε ≠ 0 → c ε ≠ 0)
    (hcTop : ∀ ε, 0 < ε → c ε ≠ ∞)
    (hfibre : ∀ alpha,
      (∑' b : (label ⁻¹' ({alpha} : Set ι)),
        ∫⁻ x, G b x ∂μ.restrict (E b)) ≤ ownerMass alpha)
    (hdom : ∀ ε, 0 < ε → ∀ n,
      ∀ᵐ x ∂μ.restrict (E n), g ε x / c ε ≤ G n x) :
    ∀ ε, 0 < ε → ∀ n,
      (∫⁻ x, g ε x ∂μ.restrict (E n)) ≤ c ε * ownerMass (label n) := by
  intro ε hε n
  calc
    (∫⁻ x, g ε x ∂μ.restrict (E n)) ≤
        c ε * (∫⁻ x, G n x ∂μ.restrict (E n)) :=
      lintegral_le_scale_mul_of_ae_div_le (hc0 ε hε (ne_of_gt hε))
        (hcTop ε hε) (hdom ε hε n)
    _ ≤ c ε * ownerMass (label n) := by
      exact mul_le_mul_right (@cell_integral_le_owner_of_fibre_budget X ι _ _ μ E G label ownerMass hfibre n) _

end
end VPSP.N2PhysicalSpecCellBoundFromOwnerFibre20260926

#print axioms VPSP.N2PhysicalSpecCellBoundFromOwnerFibre20260926.cell_integral_le_owner_of_fibre_budget
#print axioms VPSP.N2PhysicalSpecCellBoundFromOwnerFibre20260926.cellBound_of_normalized_domination_and_fibre_budget
