import Research.NoiseSelectedRectification.P2NSRSRescaledEvidenceFloorBridge20250925
import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail

namespace VPSP.P2NSRSMinimumRankComplementSuppression20260925

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSRescaledEvidenceFloorBridge
open VPSP.P2NSRSRescaledPosteriorKernel
open VPSP.P1EnergyGapPosteriorTail

noncomputable section

/-- The F-derived minimum-rank floor is sufficient to suppress the promoted
near-level complement in the genuine finite-noise posterior.  The result
composes the rescaled denominator floor with the existing energy-gap tail
estimate; it does not assert any cellwise small-noise limit or physical
`G_q` domination. -/
theorem promotedComplement_posteriorWeight_tendsto_zero_of_minimumRank_floor
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu) :
    Tendsto
      (fun epsilon : ℝ => energyGapPosteriorRegionWeight mu
        (residualEnergy data) epsilon
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨q, c, hc, hrescaled⟩ :=
    exists_eventually_rescaledEvidence_ge_minimumRank_floor
      hclean howner prior hne
  have hevidence : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      c * epsilon ^ q ≤ energyGapEvidence mu (residualEnergy data) epsilon := by
    filter_upwards [hrescaled, self_mem_nhdsWithin] with epsilon hscale hepsilon
    have hpow : 0 < epsilon ^ q := pow_pos hepsilon q
    have hmul := mul_le_mul_of_nonneg_right hscale hpow.le
    have hEq := rescaledTotalResidualEvidence_eq data mu q hepsilon
    calc
      c * epsilon ^ q ≤ rescaledTotalResidualEvidence data mu q epsilon * epsilon ^ q :=
        hmul
      _ = energyGapEvidence mu (residualEnergy data) epsilon := by
        rw [hEq]
        field_simp [ne_of_gt hpow]
  exact energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence
    mu (measurable_residualEnergy data hclean) (residualEnergy_nonneg data)
    (delta := Classical.choose hnonescape ^ 2)
    (sq_pos_of_pos (Classical.choose_spec hnonescape).1)
    hc q
    (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
    (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne).compl
    (fun x hx => residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hx)
    hevidence

end
end VPSP.P2NSRSMinimumRankComplementSuppression20260925

#print axioms VPSP.P2NSRSMinimumRankComplementSuppression20260925.promotedComplement_posteriorWeight_tendsto_zero_of_minimumRank_floor
