import Research.NoiseSelectedRectification.N2PeriodicSelectedCompactCoreSourceTube20260927
import Research.NoiseSelectedRectification.N2PeriodicSheetRescaledTangentTail20260927
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionSelection

/-! The original periodic selected tail, restricted to the physical sheet
tube, lies in the exact tangent/normal tail regions with proved likelihood
bounds. The integral handoff is a separate analytic statement. -/

namespace VPSP.N2PeriodicSelectedSheetTailGeometry20260927

open Set Metric
open Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.N2PeriodicSheetRescaledTangentTail20260927
open VPSP.P1PeriodicMixedCodimensionSelection
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionRescaledSheet

noncomputable section

def periodicSelectedPhysicalTail
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (N : ℕ) : Set (ℝ × ℝ) :=
  ⋃ n ≥ N, pairToPlane ⁻¹'
    nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

/-- A finite head of actual canonical selected cells pushes the remaining
sheet-tube cells into the same two physical regions controlled by the
periodic Gaussian estimates. The normal-band radius is half the covered
rectangle thickness to avoid a boundary ambiguity. -/
theorem exists_periodic_selected_sheetTail_subset_physicalTails
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (R : ℕ) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      periodicSelectedPhysicalTail hnonescape hne N ∩ periodicSheetTube ⊆
        periodicSheetPhysicalTangentTail R ∪ periodicSheetNormalBand (δ / 2) := by
  let K : Set ℝ := Icc (-(R : ℝ)) (R : ℝ)
  obtain ⟨N, δ, hδ, hAvoid⟩ :=
    exists_initial_periodic_selected_tail_avoids_uniform_normal_tube
      hnonescape hne K isCompact_Icc
  refine ⟨N, δ, hδ, ?_⟩
  intro p hp
  let q : ℝ × ℝ := (p.2, p.1)
  have hq : q ∈ ⋃ n ≥ N, periodicPhysicalNormalTangent ⁻¹'
      nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
    rcases Set.mem_iUnion.mp hp.1 with ⟨n, hn⟩
    rcases Set.mem_iUnion.mp hn with ⟨hnge, hncell⟩
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hnge, hncell⟩⟩
  have hnotRect : q ∉ Metric.ball (0 : ℝ) δ ×ˢ K := hAvoid hq
  by_cases hs : p.1 ∈ K
  · right
    have hnotBall : p.2 ∉ Metric.ball (0 : ℝ) δ := by
      intro hball
      exact hnotRect ⟨hball, hs⟩
    have hdist : δ ≤ |p.2| := by
      have hnot : ¬ |p.2| < δ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hnotBall
      exact le_of_not_gt hnot
    change p ∈ periodicSheetTube \ periodicSheetNormalTube (δ / 2)
    refine ⟨hp.2, ?_⟩
    intro hnormal
    have hsmall : |p.2| ≤ δ / 2 := abs_le.mpr hnormal.2
    linarith
  · left
    have hnotAbs : ¬ |p.1| ≤ (R : ℝ) := by
      intro h
      exact hs (abs_le.mp h)
    exact ⟨hp.2, le_of_lt (lt_of_not_ge hnotAbs)⟩

/-- The fixed positive-width physical normal band is negligible after
division by the rank-one noise scale. This reuses the genuine nonlinear
energy barrier, not a frozen zero-section Gaussian rate. -/
theorem periodicSheetNormalBand_mass_div_epsilon_tendsto_zero
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun epsilon : ℝ =>
      (∫ x in periodicSheetNormalBand δ,
        periodicPosteriorDensity epsilon x ∂volume) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (∫ x in periodicSheetNormalBand δ,
        periodicPosteriorDensity epsilon x ∂volume) / epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact div_nonneg
      (integral_nonneg fun x => periodicPosteriorDensity_nonneg epsilon x)
      hepsilon.le
  let C : ℝ := ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in periodicSheetNormalBand δ,
        periodicPosteriorDensity epsilon x ∂volume) / epsilon ≤
        C * (epsilon⁻¹ * Real.exp (-(δ ^ 2 / 8) * epsilon⁻¹ ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have heps : 0 < epsilon := hepsilon
    have hmass := periodicPosteriorDensity_sheetNormalBand_mass_le hδ.le hepsilon
    have htail_eq : Real.exp (-(δ ^ 2 / 4) / (2 * epsilon ^ 2)) =
        Real.exp (-(δ ^ 2 / 8) * epsilon⁻¹ ^ 2) := by
      congr 1
      field_simp [ne_of_gt heps]
      ring
    calc
      (∫ x in periodicSheetNormalBand δ,
          periodicPosteriorDensity epsilon x ∂volume) / epsilon ≤
          (Real.exp (-(δ ^ 2 / 4) / (2 * epsilon ^ 2)) * C) / epsilon :=
        div_le_div_of_nonneg_right hmass hepsilon.le
      _ = C * (epsilon⁻¹ * Real.exp (-(δ ^ 2 / 8) * epsilon⁻¹ ^ 2)) := by
        rw [htail_eq]
        field_simp [ne_of_gt heps]
  have hscale := tendsto_inv_mul_exp_neg_inv_sq
    (show 0 < δ ^ 2 / 8 by positivity)
  have hlimit : Tendsto (fun epsilon : ℝ =>
      C * (epsilon⁻¹ * Real.exp (-(δ ^ 2 / 8) * epsilon⁻¹ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hscale.const_mul C
  exact squeeze_zero' hnonneg hupper hlimit

/-- Actual selected periodic cells have a uniform finite-head rank-one
likelihood tail **inside the physical sheet tube**. The head is the original
canonical selected head, and every term is integrated on the same physical
subset. Outside-sheet isolated/cemetery reassembly remains separate. -/
theorem exists_eventual_periodic_selected_sheetTail_div_epsilon_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in periodicSelectedPhysicalTail hnonescape hne N ∩ periodicSheetTube,
        periodicPosteriorDensity epsilon x ∂volume) / epsilon < η := by
  obtain ⟨R, hR⟩ :=
    exists_uniform_periodicSheetPhysicalTangentTail_div_epsilon
      (show 0 < η / 2 by positivity)
  obtain ⟨N, δ, hδ, hsubset⟩ :=
    exists_periodic_selected_sheetTail_subset_physicalTails hnonescape hne R
  have hband : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in periodicSheetNormalBand (δ / 2),
        periodicPosteriorDensity epsilon x ∂volume) / epsilon < η / 2 :=
    (periodicSheetNormalBand_mass_div_epsilon_tendsto_zero
      (show 0 < δ / 2 by positivity)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < η / 2 by positivity))
  refine ⟨N, ?_⟩
  filter_upwards [hband, self_mem_nhdsWithin] with epsilon hbandε hepsilon
  have htangent : MeasurableSet (periodicSheetPhysicalTangentTail R) := by
    unfold periodicSheetPhysicalTangentTail
    exact measurableSet_periodicSheetTube.inter
      (measurableSet_Ici.preimage measurable_fst.abs)
  have hmass :
      (∫ x in periodicSelectedPhysicalTail hnonescape hne N ∩ periodicSheetTube,
        periodicPosteriorDensity epsilon x ∂volume) ≤
      (∫ x in periodicSheetPhysicalTangentTail R,
        periodicPosteriorDensity epsilon x ∂volume) +
      (∫ x in periodicSheetNormalBand (δ / 2),
        periodicPosteriorDensity epsilon x ∂volume) := by
    calc
      _ ≤ ∫ x in periodicSheetPhysicalTangentTail R ∪
          periodicSheetNormalBand (δ / 2),
          periodicPosteriorDensity epsilon x ∂volume := by
        apply setIntegral_mono_set
          (integrable_periodicPosteriorDensity epsilon).integrableOn
        · exact Filter.Eventually.of_forall fun x =>
            periodicPosteriorDensity_nonneg epsilon x
        · exact Filter.Eventually.of_forall fun x hx => hsubset hx
      _ ≤ _ := periodicPosteriorDensity_setIntegral_union_le epsilon _ _
        htangent (measurableSet_periodicSheetNormalBand _)
  have hdiv := div_le_div_of_nonneg_right hmass hepsilon.le
  rw [add_div] at hdiv
  have htangentε := hR epsilon hepsilon
  linarith

/-- The physical complement of the sheet tube already has normalized mass
tending to zero. This is the exact scale needed to complete the selected
tail after the same-region sheet estimate. -/
theorem periodicSheetTube_compl_mass_div_epsilon_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      (∫ x in periodicSheetTubeᶜ,
        periodicPosteriorDensity epsilon x ∂volume) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa only [div_eq_mul_inv, mul_comm] using
    inv_mul_periodicPosteriorDensity_sheetTube_compl_mass_tendsto_zero

/-- The entire later-cell tail of the literal periodic canonical selected
allocation has an eventual epsilon-normalized physical likelihood bound.
The proof uses the same physical selected tail on both sides of the sheet
decomposition. It still retains canonical nonescape and is not the generic
NSR-S owner-G_q theorem or a posterior-law identification. -/
theorem exists_eventual_periodic_selectedPhysicalTail_div_epsilon_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in periodicSelectedPhysicalTail hnonescape hne N,
        periodicPosteriorDensity epsilon x ∂volume) / epsilon < η := by
  obtain ⟨N, hsheet⟩ :=
    exists_eventual_periodic_selected_sheetTail_div_epsilon_lt
      hnonescape hne (show 0 < η / 2 by positivity)
  have houtside : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in periodicSheetTubeᶜ,
        periodicPosteriorDensity epsilon x ∂volume) / epsilon < η / 2 :=
    periodicSheetTube_compl_mass_div_epsilon_tendsto_zero.eventually
      (Iio_mem_nhds (show (0 : ℝ) < η / 2 by positivity))
  refine ⟨N, ?_⟩
  filter_upwards [hsheet, houtside, self_mem_nhdsWithin]
    with epsilon hsheetε houtsideε hepsilon
  let S := periodicSelectedPhysicalTail hnonescape hne N
  have hdecomp :
      (∫ x in S ∩ periodicSheetTube,
        periodicPosteriorDensity epsilon x ∂volume) +
      (∫ x in S \ periodicSheetTube,
        periodicPosteriorDensity epsilon x ∂volume) =
      ∫ x in S, periodicPosteriorDensity epsilon x ∂volume :=
    integral_inter_add_sdiff measurableSet_periodicSheetTube
      (integrable_periodicPosteriorDensity epsilon).integrableOn
  have hcompl :
      (∫ x in S \ periodicSheetTube,
        periodicPosteriorDensity epsilon x ∂volume) ≤
      ∫ x in periodicSheetTubeᶜ,
        periodicPosteriorDensity epsilon x ∂volume := by
    apply setIntegral_mono_set
      (integrable_periodicPosteriorDensity epsilon).integrableOn
    · exact Filter.Eventually.of_forall fun x =>
        periodicPosteriorDensity_nonneg epsilon x
    · exact Filter.Eventually.of_forall fun x hx => hx.2
  have hdiv := div_le_div_of_nonneg_right hcompl hepsilon.le
  change (∫ x in S \ periodicSheetTube,
      periodicPosteriorDensity epsilon x ∂volume) / epsilon ≤ _ at hdiv
  have hsheetε' :
      (∫ x in S ∩ periodicSheetTube,
        periodicPosteriorDensity epsilon x ∂volume) / epsilon < η / 2 := hsheetε
  calc
    (∫ x in S, periodicPosteriorDensity epsilon x ∂volume) / epsilon =
        ((∫ x in S ∩ periodicSheetTube,
          periodicPosteriorDensity epsilon x ∂volume) +
          (∫ x in S \ periodicSheetTube,
          periodicPosteriorDensity epsilon x ∂volume)) / epsilon := by
            rw [hdecomp]
    _ = (∫ x in S ∩ periodicSheetTube,
          periodicPosteriorDensity epsilon x ∂volume) / epsilon +
        (∫ x in S \ periodicSheetTube,
          periodicPosteriorDensity epsilon x ∂volume) / epsilon := add_div _ _ _
    _ < η := by linarith

end
end VPSP.N2PeriodicSelectedSheetTailGeometry20260927

#print axioms VPSP.N2PeriodicSelectedSheetTailGeometry20260927.exists_periodic_selected_sheetTail_subset_physicalTails
#print axioms VPSP.N2PeriodicSelectedSheetTailGeometry20260927.periodicSheetNormalBand_mass_div_epsilon_tendsto_zero
#print axioms VPSP.N2PeriodicSelectedSheetTailGeometry20260927.exists_eventual_periodic_selected_sheetTail_div_epsilon_lt
#print axioms VPSP.N2PeriodicSelectedSheetTailGeometry20260927.periodicSheetTube_compl_mass_div_epsilon_tendsto_zero
#print axioms VPSP.N2PeriodicSelectedSheetTailGeometry20260927.exists_eventual_periodic_selectedPhysicalTail_div_epsilon_lt
