import Research.NoiseSelectedRectification.N3SelectedCellInteriorRectangle20260926
import Research.NoiseSelectedRectification.N3CanonicalFirstSourceZeroIncidence20260926
import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail

/-! A genuine full-evidence floor from one interior selected zero point,
without assuming a fixed-cell limit. -/

namespace VPSP.N3InteriorSelectedCellFullEvidenceFloor20260926

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P1EnergyGapComplement VPSP.P1EnergyGapPosteriorTail
open VPSP.N3SelectedCellInteriorRectangle20260926
open VPSP.N3CanonicalFirstSourceZeroIncidence20260926

noncomputable section

/-- One actual selected cell with an interior clean zero point gives the
full Gaussian evidence a positive lower bound at that point's normal rank. -/
theorem exists_fullEvidence_positive_floor_of_selectedCell_interior
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (n : ℕ)
    (hinterior : x ∈ interior
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        c * epsilon ^ data.normalRank x ≤
          energyGapEvidence mu (residualEnergy data) epsilon) := by
  obtain ⟨c, hc, hfloor⟩ :=
    exists_selectedCell_positive_floor_of_interior_stratum_point
      hclean howner hnonescape hne prior alpha hx n hinterior
  refine ⟨c, hc, ?_⟩
  filter_upwards [hfloor, self_mem_nhdsWithin] with epsilon hcell hepsilon
  have hpow : 0 < epsilon ^ data.normalRank x := pow_pos hepsilon _
  have hcell' : c * epsilon ^ data.normalRank x ≤
      ∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon z ∂mu := by
    have h := mul_le_mul_of_nonneg_right hcell hpow.le
    calc
      c * epsilon ^ data.normalRank x ≤
          ((∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
            residualGaussianLikelihood data epsilon z ∂mu) /
              epsilon ^ data.normalRank x) * epsilon ^ data.normalRank x := h
      _ = ∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon z ∂mu := by
        field_simp [ne_of_gt hpow]
  have hlike : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hmono :
      (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon z ∂mu) ≤
      ∫ z, residualGaussianLikelihood data epsilon z ∂mu :=
    setIntegral_le_integral hlike
      (Filter.Eventually.of_forall fun z => Real.exp_nonneg _)
  calc
    c * epsilon ^ data.normalRank x ≤ _ := hcell'
    _ ≤ ∫ z, residualGaussianLikelihood data epsilon z ∂mu := hmono
    _ = energyGapEvidence mu (residualEnergy data) epsilon := by
      rw [residualGaussianLikelihood_eq_energyGapLikelihood]
      rfl

/-- The actual first canonical source supplies the interior point required
above, so the full evidence has a positive floor without an extra incidence
hypothesis. The exponent is the first source centre's normal rank. -/
theorem exists_fullEvidence_positive_floor_from_first_selectedCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (prior : GaussianPriorCompatibility data mu) :
    ∃ (alpha : ι) (x : NSRSAmbient d) (c : ℝ),
      x ∈ data.stratum alpha ∧ 0 < c ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        c * epsilon ^ data.normalRank x ≤
          energyGapEvidence mu (residualEnergy data) epsilon) := by
  obtain ⟨alpha, x, hx, hinterior⟩ :=
    exists_zero_stratum_point_in_first_cell_interior
      data hclean howner hnonescape hne
  obtain ⟨c, hc, hfloor⟩ :=
    exists_fullEvidence_positive_floor_of_selectedCell_interior
      hclean howner hnonescape hne prior alpha hx 0 hinterior
  exact ⟨alpha, x, c, hx, hc, hfloor⟩

end
end VPSP.N3InteriorSelectedCellFullEvidenceFloor20260926

#print axioms VPSP.N3InteriorSelectedCellFullEvidenceFloor20260926.exists_fullEvidence_positive_floor_of_selectedCell_interior
#print axioms VPSP.N3InteriorSelectedCellFullEvidenceFloor20260926.exists_fullEvidence_positive_floor_from_first_selectedCell
