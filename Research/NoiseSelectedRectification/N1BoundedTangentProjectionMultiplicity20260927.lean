import Mathlib
import Research.NoiseSelectedRectification.N1SummableOffFibrePhysicalCharge20260927

/-! A quantitative replacement for disjoint tangent bases: bounded
projection multiplicity controls the total weighted tangent charge. -/

namespace VPSP.N1BoundedTangentProjectionMultiplicity20260927

open Set MeasureTheory
open scoped ENNReal
open VPSP.N1SummableOffFibrePhysicalCharge20260927
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression

noncomputable section

attribute [local instance] Classical.propDecidable

theorem tsum_restricted_charge_le_multiplicity
    {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (B : ℕ → Set T) (hB : ∀ n, MeasurableSet (B n))
    (G : T → ℝ≥0∞) (hG : Measurable G)
    (M : ℝ≥0∞)
    (hmult : ∀ t, (∑' n, if t ∈ B n then (1 : ℝ≥0∞) else 0) ≤ M) :
    (∑' n, ∫⁻ t in B n, G t ∂ν) ≤ M * ∫⁻ t, G t ∂ν := by
  classical
  let χ : ℕ → T → ℝ≥0∞ := fun n t => if t ∈ B n then 1 else 0
  have hχ (n : ℕ) : Measurable (χ n) := by
    dsimp [χ]
    exact Measurable.ite (hB n) measurable_const measurable_const
  have hterm (n : ℕ) : AEMeasurable (fun t => χ n t * G t) ν :=
    ((hχ n).mul hG).aemeasurable
  have hset (n : ℕ) : (∫⁻ t in B n, G t ∂ν) =
      ∫⁻ t, χ n t * G t ∂ν := by
    rw [← lintegral_indicator (hB n)]
    congr 1
    funext t
    by_cases ht : t ∈ B n <;> simp [χ, ht]
  have hsum : (∑' n, ∫⁻ t in B n, G t ∂ν) =
      ∫⁻ t, (∑' n, χ n t) * G t ∂ν := by
    simp_rw [hset]
    rw [← lintegral_tsum hterm]
    congr 1
    funext t
    rw [ENNReal.tsum_mul_right]
  rw [hsum]
  calc
    (∫⁻ t, (∑' n, χ n t) * G t ∂ν) ≤
        ∫⁻ t, M * G t ∂ν := by
      apply lintegral_mono
      intro t
      exact mul_le_mul_left (hmult t) (G t)
    _ = M * ∫⁻ t, G t ∂ν := by
      rw [lintegral_const_mul]
      exact hG

/-- A variable overlap envelope suffices when its product with the common
tangent density is integrable. This permits high local overlap where the
Gaussian weight is small. -/
theorem tsum_restricted_charge_le_weighted_overlap
    {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (B : ℕ → Set T) (hB : ∀ n, MeasurableSet (B n))
    (G H : T → ℝ≥0∞) (hG : Measurable G)
    (hmult : ∀ t, (∑' n, if t ∈ B n then (1 : ℝ≥0∞) else 0) ≤ H t) :
    (∑' n, ∫⁻ t in B n, G t ∂ν) ≤ ∫⁻ t, H t * G t ∂ν := by
  classical
  let χ : ℕ → T → ℝ≥0∞ := fun n t => if t ∈ B n then 1 else 0
  have hterm (n : ℕ) : AEMeasurable (fun t => χ n t * G t) ν := by
    have hχ : Measurable (χ n) := by
      dsimp [χ]
      exact Measurable.ite (hB n) measurable_const measurable_const
    exact (hχ.mul hG).aemeasurable
  have hset (n : ℕ) : (∫⁻ t in B n, G t ∂ν) =
      ∫⁻ t, χ n t * G t ∂ν := by
    rw [← lintegral_indicator (hB n)]
    congr 1
    funext t
    by_cases ht : t ∈ B n <;> simp [χ, ht]
  simp_rw [hset]
  rw [← lintegral_tsum hterm]
  apply lintegral_mono
  intro t
  change (∑' n, χ n t * G t) ≤ H t * G t
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (hmult t) (G t)

/-- The quantitative weighted-overlap budget is exactly what the physical
tail consumer needs for coefficient summability. -/
theorem summable_restricted_charge_toReal_of_weighted_overlap
    {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (B : ℕ → Set T) (hB : ∀ n, MeasurableSet (B n))
    (G H : T → ℝ≥0∞) (hG : Measurable G)
    (hmult : ∀ t, (∑' n, if t ∈ B n then (1 : ℝ≥0∞) else 0) ≤ H t)
    (hbudget : (∫⁻ t, H t * G t ∂ν) ≠ ∞) :
    Summable (fun n => (∫⁻ t in B n, G t ∂ν).toReal) := by
  have hle := tsum_restricted_charge_le_weighted_overlap ν B hB G H hG hmult
  exact ENNReal.summable_toReal (ne_top_of_le_ne_top hbudget hle)

/-- A finite overlap multiplicity and finite common tangent mass yield a
summable real-valued charge sequence for the actual-cell tail consumer. -/
theorem summable_restricted_charge_toReal_of_multiplicity
    {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (B : ℕ → Set T) (hB : ∀ n, MeasurableSet (B n))
    (G : T → ℝ≥0∞) (hG : Measurable G)
    (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hGfinite : (∫⁻ t, G t ∂ν) ≠ ∞)
    (hmult : ∀ t, (∑' n, if t ∈ B n then (1 : ℝ≥0∞) else 0) ≤ M) :
    Summable (fun n => (∫⁻ t in B n, G t ∂ν).toReal) := by
  have hle := tsum_restricted_charge_le_multiplicity ν B hB G hG M hmult
  have hfinite : (∑' n, ∫⁻ t in B n, G t ∂ν) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hM hGfinite) hle
  exact ENNReal.summable_toReal hfinite

/-- One finite Gaussian-weighted overlap budget replaces disjoint tangent
bases in the literal canonical selected-cell tail theorem. The whole-cell
off-fibre COV bound remains an explicit local geometric premise. -/
theorem exists_uniform_actualSelected_tail_of_bounded_tangent_overlap
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ)
    {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (B : ℕ → Set T) (hB : ∀ n, MeasurableSet (B n))
    (G : T → ℝ≥0∞) (hG : Measurable G)
    (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hGfinite : (∫⁻ t, G t ∂ν) ≠ ∞)
    (hmult : ∀ t, (∑' n, if t ∈ B n then (1 : ℝ≥0∞) else 0) ≤ M)
    (D : ℝ)
    (hlocal : ∀ n ε, 0 < ε →
      (∫ z in nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne n,
        residualGaussianLikelihood data ε z ∂mu) ≤
          (D * (∫⁻ t in B n, G t ∂ν).toReal) * ε ^ q)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε →
      (∫ z in allocatedTail
        (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N,
        residualGaussianLikelihood data ε z ∂mu) / ε ^ q < η := by
  exact exists_uniform_actualSelected_tail_of_summable_physical_charge
    data hclean howner hnonescape hne mu q
    (fun n => D * (∫⁻ t in B n, G t ∂ν).toReal)
    ((summable_restricted_charge_toReal_of_multiplicity ν B hB G hG M hM
      hGfinite hmult).mul_left D) hlocal hη

/-- Same original physical allocation, now allowing nonuniform projection
overlap controlled by a single integrable weighted multiplicity budget. -/
theorem exists_uniform_actualSelected_tail_of_integrable_tangent_overlap
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ)
    {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (B : ℕ → Set T) (hB : ∀ n, MeasurableSet (B n))
    (G H : T → ℝ≥0∞) (hG : Measurable G)
    (hmult : ∀ t, (∑' n, if t ∈ B n then (1 : ℝ≥0∞) else 0) ≤ H t)
    (hbudget : (∫⁻ t, H t * G t ∂ν) ≠ ∞)
    (D : ℝ)
    (hlocal : ∀ n ε, 0 < ε →
      (∫ z in nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne n,
        residualGaussianLikelihood data ε z ∂mu) ≤
          (D * (∫⁻ t in B n, G t ∂ν).toReal) * ε ^ q)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε →
      (∫ z in allocatedTail
        (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N,
        residualGaussianLikelihood data ε z ∂mu) / ε ^ q < η := by
  exact exists_uniform_actualSelected_tail_of_summable_physical_charge
    data hclean howner hnonescape hne mu q
    (fun n => D * (∫⁻ t in B n, G t ∂ν).toReal)
    ((summable_restricted_charge_toReal_of_weighted_overlap
      ν B hB G H hG hmult hbudget).mul_left D) hlocal hη

end
end VPSP.N1BoundedTangentProjectionMultiplicity20260927

#print axioms VPSP.N1BoundedTangentProjectionMultiplicity20260927.tsum_restricted_charge_le_multiplicity
#print axioms VPSP.N1BoundedTangentProjectionMultiplicity20260927.tsum_restricted_charge_le_weighted_overlap
#print axioms VPSP.N1BoundedTangentProjectionMultiplicity20260927.summable_restricted_charge_toReal_of_multiplicity
#print axioms VPSP.N1BoundedTangentProjectionMultiplicity20260927.summable_restricted_charge_toReal_of_weighted_overlap
#print axioms VPSP.N1BoundedTangentProjectionMultiplicity20260927.exists_uniform_actualSelected_tail_of_bounded_tangent_overlap
#print axioms VPSP.N1BoundedTangentProjectionMultiplicity20260927.exists_uniform_actualSelected_tail_of_integrable_tangent_overlap
