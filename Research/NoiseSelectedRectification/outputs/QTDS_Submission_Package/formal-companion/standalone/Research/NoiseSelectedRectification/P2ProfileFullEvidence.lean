import Research.NoiseSelectedRectification.P2ProfileSharedRemainders

/-!
# Full nonperiodic profile evidence asymptotic

The selected sheet, rank-two root branch, and exterior complement are now one
literal physical partition. This module upgrades the selected-sheet limit to
the genuine full ambient evidence; no lower-floor normalization is used here.
-/

namespace VPSP.P2ProfileFullEvidence

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileSheetEvidence
open VPSP.P2ProfileSheetBoundary
open VPSP.P2ProfileFullPhysicalAssembly
open VPSP.P2ProfileSharedRemainders

noncomputable section

/-- The actual full evidence has the selected-sheet first-order limit. -/
theorem fullProfileEvidence_scaled_tendsto
    (profile : UniformlySeparatedSimpleRootProfile) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume)) := by
  rcases exists_sharedProfileRemainders_scaled_tendsto_zero profile with
    ⟨_c, rho, sigma, _epsilon₀, _gap, _hc, _hrho, hrho_quarter, _hsigma,
      hsigma_rho, _hepsilon₀, _hgap, hroot, hcomplement⟩
  have hsigma_quarter : sigma ≤ 1 / 4 := hsigma_rho.trans hrho_quarter
  have hsheet := inv_mul_strictProfileSheetTube_evidence_tendsto profile
  have hsum := (hsheet.add hroot).add hcomplement
  have hsum' : Tendsto (fun epsilon : ℝ =>
      (epsilon⁻¹ * ∫ z in VPSP.P2StrictProfileTubeGeometry.strictProfileSheetTube,
        profileDensity profile epsilon z ∂volume) +
      (epsilon⁻¹ * ∫ z in ⋃ r : profile.roots,
        VPSP.P2StrictProfileTubeGeometry.strictProfileRootTube (r : ℝ) sigma,
          profileDensity profile epsilon z ∂volume) +
      (epsilon⁻¹ * ∫ z in (VPSP.P2ProfileLiteralComplementGap.strictProfileTubeUnion profile sigma)ᶜ,
        profileDensity profile epsilon z ∂volume))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume)) := by
    simpa using hsum
  apply Tendsto.congr' ?_ hsum'
  filter_upwards with epsilon
  rw [fullProfileEvidence_eq_sheet_add_root_add_complement profile hsigma_quarter]
  ring

end

end VPSP.P2ProfileFullEvidence

#print axioms VPSP.P2ProfileFullEvidence.fullProfileEvidence_scaled_tendsto
