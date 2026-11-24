import Research.NoiseSelectedRectification.P2NSRSLocalEvidenceLower
import Research.NoiseSelectedRectification.P2NSRSRescaledPosteriorKernel

namespace VPSP.P2NSRSRescaledEvidenceFloorBridge

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSLocalEvidenceLower
open VPSP.P2NSRSRescaledPosteriorKernel
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P1EnergyGapPosteriorTail
open VPSP.P1EnergyGapComplement

noncomputable section

/-- The minimum-rank full evidence floor becomes a genuine uniform lower bound
for the rescaled denominator on a positive-noise neighbourhood.  This is a
denominator middleware theorem: it does not assert that the rescaled
denominator converges, nor does it identify its limit. -/
theorem exists_eventually_rescaledEvidence_ge_minimumRank_floor
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) :
    ∃ q : ℕ, ∃ c : ℝ, 0 < c ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ rescaledTotalResidualEvidence data mu q epsilon) := by
  obtain ⟨q, _hex, hmin, c, hc, epsilon0, hepsilon0, hfloor⟩ :=
    exists_minimumRank_fullEvidence_floor hclean howner prior hne
  refine ⟨q, c, hc, ?_⟩
  have hlt : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon < epsilon0 :=
    Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hepsilon0)
  filter_upwards [self_mem_nhdsWithin, hlt] with epsilon hepsilon hepsilon_lt
  have hepsilon_le : epsilon ≤ epsilon0 := le_of_lt hepsilon_lt
  have hpow : 0 < epsilon ^ q := pow_pos hepsilon q
  have hfloor' := hfloor epsilon hepsilon hepsilon_le
  rw [rescaledTotalResidualEvidence_eq data mu q hepsilon]
  have hmul := mul_le_mul_of_nonneg_left hfloor' (inv_nonneg.mpr hpow.le)
  calc
    c = (epsilon ^ q)⁻¹ * (c * epsilon ^ q) := by
      field_simp
    _ ≤ (epsilon ^ q)⁻¹ * ∫ z, energyGapLikelihood (residualEnergy data) epsilon z ∂mu := by
      simpa only [VPSP.P2NSRSPromotedComplementTail.residualGaussianLikelihood_eq_energyGapLikelihood]
        using hmul

end
end VPSP.P2NSRSRescaledEvidenceFloorBridge

#print axioms VPSP.P2NSRSRescaledEvidenceFloorBridge.exists_eventually_rescaledEvidence_ge_minimumRank_floor
