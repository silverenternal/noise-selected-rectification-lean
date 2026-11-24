import Research.NoiseSelectedRectification.P2ProfileFullEvidence

/-!
# Full nonperiodic profile observable asymptotic

This is the numerator counterpart of the full evidence asymptotic.  It does
not reweight or truncate the posterior: the literal ambient integral is split
into the selected sheet, the countable rank-two root tubes, and the exterior
complement on one common physical allocation.  The latter two are signed
`o(epsilon)` remainders for every bounded continuous observable.
-/

namespace VPSP.P2ProfileFullObservable

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileSheetEvidence
open VPSP.P2ProfileSheetObservable
open VPSP.P2ProfileSheetBoundary
open VPSP.P2ProfileFullPhysicalAssembly
open VPSP.P2ProfileSharedRemainders
open VPSP.P2ProfileFullEvidence

noncomputable section

/-- The genuine full ambient observable numerator has the selected-sheet
first-order limit.  In particular, no unproved cancellation across the
countable root family is used. -/
theorem fullProfileObservable_scaled_tendsto
    (profile : UniformlySeparatedSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ z : ℝ × ℝ, test z * profileDensity profile epsilon z ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileAmbientObservableLimitDensity profile test p ∂volume)) := by
  rcases exists_sharedProfileObservableRemainders_scaled_tendsto_zero
    profile test bound hbound with
    ⟨_c, rho, sigma, _epsilon₀, _gap, _hc, _hrho, hrho_quarter, _hsigma,
      hsigma_rho, _hepsilon₀, _hgap, hroot, hcomplement⟩
  have hsigma_quarter : sigma ≤ 1 / 4 := hsigma_rho.trans hrho_quarter
  have hsheet := inv_mul_strictProfileSheetTube_ambientObservable_numerator_tendsto
    profile test hcontinuous bound hbound
  have hsum := (hsheet.add hroot).add hcomplement
  have hsum' : Tendsto (fun epsilon : ℝ =>
      (epsilon⁻¹ * ∫ z in VPSP.P2StrictProfileTubeGeometry.strictProfileSheetTube,
        test z * profileDensity profile epsilon z ∂volume) +
      (epsilon⁻¹ * ∫ z in ⋃ r : profile.roots,
        VPSP.P2StrictProfileTubeGeometry.strictProfileRootTube (r : ℝ) sigma,
          test z * profileDensity profile epsilon z ∂volume) +
      (epsilon⁻¹ * ∫ z in (VPSP.P2ProfileLiteralComplementGap.strictProfileTubeUnion profile sigma)ᶜ,
        test z * profileDensity profile epsilon z ∂volume))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileAmbientObservableLimitDensity profile test p ∂volume)) := by
    simpa using hsum
  apply Tendsto.congr' ?_ hsum'
  filter_upwards with epsilon
  rw [fullProfileObservable_eq_sheet_add_root_add_complement profile hsigma_quarter
    test hcontinuous bound hbound]
  ring

/-- Expectation of a bounded observable under the genuine normalized ambient
posterior.  It is introduced only after positivity of the finite-noise
evidence is available, so it is not a formal quotient of a selected-piece
proxy. -/
def profilePosteriorExpectation (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (test : ℝ × ℝ → ℝ) : ℝ :=
  (∫ z : ℝ × ℝ, test z * profileDensity profile epsilon z ∂volume) /
    (∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume)

/-- Full normalized posterior expectations converge to the selected-sheet
law for every bounded continuous ambient observable.  The proof divides two
genuine full-space first-order asymptotics, whose common normalizing factor
is cancelled only on the positive-noise filter. -/
theorem profilePosteriorExpectation_tendsto_sheetLimit
    (profile : UniformlySeparatedSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => profilePosteriorExpectation profile epsilon test)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ, profileAmbientObservableLimitDensity profile test p ∂volume) /
        (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume))) := by
  have hnumerator := fullProfileObservable_scaled_tendsto profile test hcontinuous bound hbound
  have hdenominator := fullProfileEvidence_scaled_tendsto profile
  have hlimit_pos := profileSheetRescaledLimitDensity_integral_pos profile
  have hratio := hnumerator.div hdenominator hlimit_pos.ne'
  apply Tendsto.congr' ?_ hratio
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  unfold profilePosteriorExpectation
  exact mul_div_mul_left
    (∫ z : ℝ × ℝ, test z * profileDensity profile epsilon z ∂volume)
    (∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume)
    (inv_ne_zero (ne_of_gt hepsilon))

/-- The preceding full-posterior law applies in particular to every bounded
Lipschitz test.  This is the exact test-function content needed for the
bounded-Lipschitz topology; construction of the named limiting probability
measure is intentionally a separate promotion step. -/
theorem profilePosteriorExpectation_tendsto_sheetLimit_of_lipschitz
    (profile : UniformlySeparatedSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (lipschitz : LipschitzWith K test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => profilePosteriorExpectation profile epsilon test)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ, profileAmbientObservableLimitDensity profile test p ∂volume) /
        (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume))) :=
  profilePosteriorExpectation_tendsto_sheetLimit profile test lipschitz.continuous bound hbound

end

end VPSP.P2ProfileFullObservable

#print axioms VPSP.P2ProfileFullObservable.fullProfileObservable_scaled_tendsto
#print axioms VPSP.P2ProfileFullObservable.profilePosteriorExpectation_tendsto_sheetLimit
#print axioms VPSP.P2ProfileFullObservable.profilePosteriorExpectation_tendsto_sheetLimit_of_lipschitz
