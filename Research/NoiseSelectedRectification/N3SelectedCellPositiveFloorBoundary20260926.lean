import Research.NoiseSelectedRectification.N3ActualCellPositiveRectangleCriterion20260926
import Research.NoiseSelectedRectification.N2SelectedCellGlobalZeroNormalArea20260926

/-!
# Fixed-cell positivity boundary

The promoted allocation is a disjointification of an open-ball cover.  A
repeated source ball yields an empty later cell.  More generally, a positive
residual-energy gap on one literal selected cell forces its rescaled evidence
to vanish at every finite normal-rank power.  Thus the existing square COV
and zero-section area formula cannot supply positivity for every cell.
-/

namespace VPSP.N3SelectedCellPositiveFloorBoundary20260926

open Filter Topology MeasureTheory Set Metric
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P1EnergyGapComplement
open VPSP.P1EnergyGapPosteriorTail
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926

noncomputable section

/-- Repetition is permitted by the countable-cover enumeration; disjointifying
two identical genuine open balls makes the second selected cell empty. -/
theorem repeated_open_ball_second_cell_empty :
    disjointifyCover (fun _ : ℕ => ball (0 : ℝ) 1) 1 = ∅ := by
  ext x
  simp [disjointifyCover]

/-- On the literal promoted allocation, any source repeated (or covered) by
an earlier source has an empty cell.  The countable enumeration does not
exclude this case. -/
theorem selectedCell_empty_of_source_contained_in_earlier_source
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {n k : ℕ} (hkn : k < n)
    (hsub : nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n ⊆
      nearLevelCanonicalAllocationSource data hclean howner hnonescape hne k) :
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  have hzsource : z ∈ nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n :=
    hz.1
  have hzprior : z ∈ ⋃ j ∈ (Finset.range n : Set ℕ),
      nearLevelCanonicalAllocationSource data hclean howner hnonescape hne j :=
    Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hkn, hsub hzsource⟩⟩
  exact hz.2 hzprior

/-- The global zero-normal area identity is vacuous for precisely such a
selected cell: its actual section is empty. -/
theorem selectedZeroNormalSection_empty_of_source_contained_in_earlier_source
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {n k : ℕ} (hkn : k < n)
    (hsub : nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n ⊆
      nearLevelCanonicalAllocationSource data hclean howner hnonescape hne k) :
    selectedZeroNormalSection data hclean howner hnonescape hne n = ∅ := by
  have hcell := selectedCell_empty_of_source_contained_in_earlier_source
    data hclean howner hnonescape hne hkn hsub
  simp [selectedZeroNormalSection, selectedCellChartImage, hcell]

/-- A strictly positive residual gap on a literal selected cell makes its
actual likelihood integral negligible at any fixed polynomial scale. -/
theorem selectedCell_rescaled_evidence_tendsto_zero_of_gap
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (n q : ℕ) {delta : ℝ} (hdelta : 0 < delta)
    (hgap : ∀ x ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      delta ≤ residualEnergy data x) :
    Tendsto (fun epsilon : ℝ =>
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon x ∂mu) / epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htail := rescaled_energyGap_tail_tendsto_zero hdelta q
  apply squeeze_zero'
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      apply div_nonneg
      · apply integral_nonneg_of_ae
        exact ae_restrict_of_ae (ae_of_all mu fun x =>
          (residualGaussianLikelihood_nonneg_le_one data hepsilon x).1)
      · exact (pow_pos hepsilon _).le)
    ?_ htail
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  apply div_le_div_of_nonneg_right _ (pow_pos hepsilon _).le
  rw [residualGaussianLikelihood_eq_energyGapLikelihood]
  exact setIntegral_energyGapLikelihood_le_gapExponential mu
    (measurable_residualEnergy data hclean) (residualEnergy_nonneg data)
    hepsilon _ (measurableSet_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n) hgap

/-- A gapped selected cell cannot satisfy the N3 positive-floor conclusion. -/
theorem no_selectedCell_positive_floor_of_gap
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (n q : ℕ) {delta : ℝ} (hdelta : 0 < delta)
    (hgap : ∀ x ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      delta ≤ residualEnergy data x) :
    ¬ ∃ c : ℝ, 0 < c ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon x ∂mu) / epsilon ^ q) := by
  rintro ⟨c, hc, hfloor⟩
  have hzero := selectedCell_rescaled_evidence_tendsto_zero_of_gap
    data hclean howner hnonescape hne mu n q hdelta hgap
  exact (not_lt_of_ge (ge_of_tendsto hzero hfloor)) hc

end
end VPSP.N3SelectedCellPositiveFloorBoundary20260926

#print axioms VPSP.N3SelectedCellPositiveFloorBoundary20260926.repeated_open_ball_second_cell_empty
#print axioms VPSP.N3SelectedCellPositiveFloorBoundary20260926.selectedCell_empty_of_source_contained_in_earlier_source
#print axioms VPSP.N3SelectedCellPositiveFloorBoundary20260926.selectedZeroNormalSection_empty_of_source_contained_in_earlier_source
#print axioms VPSP.N3SelectedCellPositiveFloorBoundary20260926.selectedCell_rescaled_evidence_tendsto_zero_of_gap
#print axioms VPSP.N3SelectedCellPositiveFloorBoundary20260926.no_selectedCell_positive_floor_of_gap
