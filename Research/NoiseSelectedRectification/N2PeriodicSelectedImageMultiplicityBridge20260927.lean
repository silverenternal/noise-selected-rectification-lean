import Research.NoiseSelectedRectification.N2PeriodicOriginalSheetProjectionOwnerTransfer20260927
import Research.NoiseSelectedRectification.N2SelectedCellIntegratedGaussian20260926

/-! A countable image-side overlap budget. This bridge keeps overlap explicit:
source-cell disjointness alone does not bound multiplicity after distinct
selected coordinate charts. -/

namespace VPSP.N2PeriodicSelectedImageMultiplicityBridge20260927

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- Integrating a pointwise overlap certificate charges all chart images by
one ambient integral, even when their images overlap. -/
theorem tsum_lintegral_restrict_le_of_pointwise_multiplicity
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : ℕ → Set X) (hI : ∀ n, MeasurableSet (I n))
    (g : X → ℝ≥0∞) (hg : Measurable g) (M : ℝ≥0∞)
    (hocc : ∀ x, (∑' n : ℕ, (I n).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ M) :
    (∑' n : ℕ, ∫⁻ x in I n, g x ∂μ) ≤ M * ∫⁻ x, g x ∂μ := by
  have hmeas : ∀ n : ℕ, AEMeasurable ((I n).indicator g) μ := by
    intro n
    exact (hg.indicator (hI n)).aemeasurable
  calc
    (∑' n : ℕ, ∫⁻ x in I n, g x ∂μ) =
        ∫⁻ x, ∑' n : ℕ, (I n).indicator g x ∂μ := by
          rw [lintegral_tsum hmeas]
          congr 1
          funext n
          exact (lintegral_indicator (hI n) g).symm
    _ ≤ ∫⁻ x, M * g x ∂μ := by
      apply lintegral_mono
      intro x
      have hfactor : (∑' n : ℕ, (I n).indicator g x) =
          (∑' n : ℕ, (I n).indicator (fun _ => (1 : ℝ≥0∞)) x) * g x := by
        calc
          _ = ∑' n : ℕ, (I n).indicator (fun _ => (1 : ℝ≥0∞)) x * g x := by
            apply tsum_congr
            intro n
            by_cases hx : x ∈ I n <;> simp [Set.indicator, hx]
          _ = _ := ENNReal.tsum_mul_right
      change (∑' n : ℕ, (I n).indicator g x) ≤ M * g x
      rw [hfactor]
      simpa only [mul_comm] using mul_le_mul_right (hocc x) (g x)
    _ = M * ∫⁻ x, g x ∂μ := by rw [lintegral_const_mul M hg]

/-- Image-side domination of each chart density plus a pointwise overlap
certificate controls the entire countable family. This is the precise
integration bridge needed after a common physical owner projection is known. -/
theorem tsum_selected_image_density_le_of_multiplicity
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : ℕ → Set X) (hI : ∀ n, MeasurableSet (I n))
    (f : ℕ → X → ℝ≥0∞) (g : X → ℝ≥0∞) (hg : Measurable g)
    (C M : ℝ≥0∞)
    (hdom : ∀ n x, x ∈ I n → f n x ≤ C * g x)
    (hocc : ∀ x, (∑' n : ℕ, (I n).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ M) :
    (∑' n : ℕ, ∫⁻ x in I n, f n x ∂μ) ≤
      (C * M) * ∫⁻ x, g x ∂μ := by
  have hcell : ∀ n : ℕ,
      (∫⁻ x in I n, f n x ∂μ) ≤
        C * (∫⁻ x in I n, g x ∂μ) := by
    intro n
    calc
      (∫⁻ x in I n, f n x ∂μ) ≤
          ∫⁻ x in I n, C * g x ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hI n)] with x hx
        exact hdom n x hx
      _ = C * (∫⁻ x in I n, g x ∂μ) := by
        exact lintegral_const_mul C hg
  calc
    (∑' n : ℕ, ∫⁻ x in I n, f n x ∂μ) ≤
        ∑' n : ℕ, C * (∫⁻ x in I n, g x ∂μ) :=
          ENNReal.tsum_le_tsum hcell
    _ = C * (∑' n : ℕ, ∫⁻ x in I n, g x ∂μ) := by
      exact ENNReal.tsum_mul_left
    _ ≤ C * (M * ∫⁻ x, g x ∂μ) := by
      exact mul_le_mul_right (tsum_lintegral_restrict_le_of_pointwise_multiplicity
        μ I hI g hg M hocc) C
    _ = (C * M) * ∫⁻ x, g x ∂μ := (mul_assoc _ _ _).symm


open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2PeriodicOriginalSheetProjectionOwnerTransfer20260927

/-- The overlap consumer instantiated on the genuine chart images of the
canonical selected allocation. The occupancy hypothesis is deliberately
explicit: disjoint allocated source cells do not imply disjoint images. -/
theorem originalSelected_chartImage_tsum_le_of_multiplicity
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (f : ℕ → Plane → ℝ≥0∞) (g : Plane → ℝ≥0∞)
    (hg : Measurable g) (C M : ℝ≥0∞)
    (hdom : ∀ n w,
      w ∈ selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n →
      f n w ≤ C * g w)
    (hocc : ∀ w,
      (∑' n : ℕ,
        (selectedCellChartImage periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).indicator
            (fun _ => (1 : ℝ≥0∞)) w) ≤ M) :
    (∑' n : ℕ,
      ∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        f n w ∂volume) ≤
      (C * M) * ∫⁻ w, g w ∂volume := by
  apply tsum_selected_image_density_le_of_multiplicity volume
    (fun n => selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
    (fun n => VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926.measurableSet_nearLevelCanonicalAllocatedCell_chart_image
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
    f g hg C M hdom hocc


/-- The actual selected chart image split according to an earlier sheet
owner of the inverse's horizontal projection. These pieces may overlap for
fixed source index; no false disjointness is imposed. -/
def originalSelectedProjectedOwnerImage
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n k : ℕ) : Set Plane :=
  {w | w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∧
    k ≤ n ∧
    nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k = Sum.inl () ∧
    pairToPlane ((planeToPair
      (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0) ∈
        nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k}

/-- Every image point of this genuine original sheet-centred cell is charged
to at least one actual allocated sheet owner with no later index. -/
theorem originalSelectedSheet_image_eq_union_earlier_projectedOwners
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0)) :
    selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n =
      ⋃ k : ℕ, originalSelectedProjectedOwnerImage hnonescape hne n k := by
  ext w
  constructor
  · intro hw
    obtain ⟨k, hkn, hlabel, hcell⟩ :=
      originalSelectedSheet_inverse_projection_has_earlier_sheet_owner
        hnonescape hne n s₀ hcentre hw
    exact Set.mem_iUnion.mpr ⟨k, ⟨hw, hkn, hlabel, hcell⟩⟩
  · intro hw
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hw
    exact hk.1

/-- Nonnegative image density of an actual selected sheet cell is bounded by
the sum of its earlier-owner pieces. This exact same-allocation integration
handoff still needs a bounded-overlap estimate to sum over all source cells. -/
theorem originalSelectedSheet_image_lintegral_le_earlierOwner_tsum
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (f : Plane → ℝ≥0∞) :
    (∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      f w ∂volume) ≤
    ∑' k : ℕ, ∫⁻ w in originalSelectedProjectedOwnerImage hnonescape hne n k,
      f w ∂volume := by
  rw [originalSelectedSheet_image_eq_union_earlier_projectedOwners
    hnonescape hne n s₀ hcentre]
  exact lintegral_iUnion_le _ _


/-- Countable reassembly on any subset of genuinely sheet-centred original
indices. In particular, the subtype may be the sheet-labelled part of the
allocation; isolated centres are not silently treated as sheet centres. -/
theorem originalSelectedSheet_image_tsum_le_projectedOwner_doubleTsum
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (S : Set ℕ)
    (s₀ : S → ℝ)
    (hcentre : ∀ i : S,
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2 =
          pairToPlane (s₀ i, 0))
    (f : ℕ → Plane → ℝ≥0∞) :
    (∑' i : S, ∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1,
      f i.1 w ∂volume) ≤
    ∑' i : S, ∑' k : ℕ,
      ∫⁻ w in originalSelectedProjectedOwnerImage hnonescape hne i.1 k,
        f i.1 w ∂volume := by
  exact ENNReal.tsum_le_tsum fun i =>
    originalSelectedSheet_image_lintegral_le_earlierOwner_tsum
      hnonescape hne i.1 (s₀ i) (hcentre i) (f i.1)

end
end VPSP.N2PeriodicSelectedImageMultiplicityBridge20260927

#print axioms VPSP.N2PeriodicSelectedImageMultiplicityBridge20260927.tsum_lintegral_restrict_le_of_pointwise_multiplicity

#print axioms VPSP.N2PeriodicSelectedImageMultiplicityBridge20260927.tsum_selected_image_density_le_of_multiplicity

#print axioms VPSP.N2PeriodicSelectedImageMultiplicityBridge20260927.originalSelectedSheet_image_eq_union_earlier_projectedOwners
#print axioms VPSP.N2PeriodicSelectedImageMultiplicityBridge20260927.originalSelectedSheet_image_lintegral_le_earlierOwner_tsum

#print axioms VPSP.N2PeriodicSelectedImageMultiplicityBridge20260927.originalSelectedSheet_image_tsum_le_projectedOwner_doubleTsum

#print axioms VPSP.N2PeriodicSelectedImageMultiplicityBridge20260927.originalSelected_chartImage_tsum_le_of_multiplicity
