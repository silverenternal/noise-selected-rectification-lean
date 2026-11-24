import Research.NoiseSelectedRectification.N3ProfileUniformAmbientWeightedSheetVariation20260927
import Research.NoiseSelectedRectification.N3ProfileRootUniformBLComparison20260927
import Research.NoiseSelectedRectification.N3ProfileCemeteryUniformSecondOrder20260927
import Research.NoiseSelectedRectification.N3ProfileUniformFirstVariationCoefficientBounds20260927
import Research.NoiseSelectedRectification.N3UniformPosteriorVariationAlgebra20260927

/-! Uniform first variation of the literal whole-plane profile posterior on
ambient unit BL observables with one common quadratic normal Taylor bound. -/

namespace VPSP.N3ProfileAmbientUniformPosteriorFirstVariation20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.N3ProfileUniformAmbientWeightedSheetVariation20260927
open VPSP.N3ProfileCemeteryUniformSecondOrder20260927
open VPSP.N3ProfileRootUniformBLComparison20260927
open VPSP.N3ProfileUniformFirstVariationCoefficientBounds20260927
open VPSP.N3UniformPosteriorVariationAlgebra20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

private theorem uniform_normalization_of_uniform_remainder
    {ι : Type*} (evidence : ℝ → ℝ) (numerator : ℝ → ι → ℝ)
    (N B : ι → ℝ) (L A M : ℝ)
    (hL : 0 < L) (hM : 0 ≤ M)
    (hcoeff : ∀ i, |N i| ≤ M ∧ |B i| ≤ M)
    (hEfirst : Tendsto (fun ε : ℝ => evidence ε / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hEsecond : Tendsto (fun ε : ℝ =>
      (evidence ε - L * ε - A * ε ^ 2) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hNsecond : ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i, |(numerator ε i - ε * N i - ε ^ 2 * B i) / ε ^ 2| < η)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      |((numerator ε i / evidence ε - N i / L) / ε -
        (B i / L - A * N i / L ^ 2))| < η := by
  let K := L ^ 2 + L * M + (L * M + M * |A|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let τ := η * L ^ 3 / (4 * (K + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτeq : 4 * (K + 1) * τ = η * L ^ 3 := by
    dsimp [τ]
    field_simp
  have hden : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), L / 2 < evidence ε / ε :=
    hEfirst.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |L - evidence ε / ε| < τ := by
    have h := hEfirst.sub_const L
    have h' := h.abs.eventually (Iio_mem_nhds (by simpa using hτ))
    simpa only [sub_self, abs_sub_comm] using h'
  have he := hEsecond.abs.eventually (Iio_mem_nhds (by simpa using hτ))
  have hn := hNsecond τ hτ
  filter_upwards [self_mem_nhdsWithin, hden, hnear, he, hn]
    with ε hε hdenε hnearε heε hnε i
  have hεnz : ε ≠ 0 := hε.ne'
  have hx : 0 < evidence ε / ε := by linarith
  have hEnz : evidence ε ≠ 0 := by
    intro hzero
    simp [hzero] at hx
  rw [posterior_firstVariation_error_identity evidence numerator N B L A ε i
    hεnz hL.ne' hEnz]
  have hbound := posterior_firstVariation_error_bound L A M τ τ
    (evidence ε / ε)
    ((numerator ε i - N i * ε - B i * ε ^ 2) / ε ^ 2)
    ((evidence ε - L * ε - A * ε ^ 2) / ε ^ 2)
    (N i) (B i) hL hM hx (hcoeff i).1 (hcoeff i).2
    (le_of_lt (by simpa only [mul_comm] using hnε i))
    heε.le hnearε.le
  have hdenprod : 0 < L ^ 2 * (evidence ε / ε) := by positivity
  have hineq : K * τ < η * (L ^ 2 * (evidence ε / ε)) := by
    have h1 : 0 < L ^ 3 := by positivity
    have h2 : L ^ 3 / 2 < L ^ 2 * (evidence ε / ε) := by
      nlinarith [mul_lt_mul_of_pos_left hdenε (sq_pos_of_pos hL)]
    have h3 : K * τ ≤ (K + 1) * τ := by nlinarith [hτ.le]
    nlinarith
  have hR : (L ^ 2 * τ + L * M * τ +
      (L * M + M * |A|) * τ) / (L ^ 2 * (evidence ε / ε)) < η := by
    apply (div_lt_iff₀ hdenprod).2
    simpa only [K, add_mul] using hineq
  exact hbound.trans_lt hR

/-- One finite-noise head and threshold control the genuine whole-plane
weighted numerator for all ambient tests sharing a quadratic normal Taylor
constant. -/
theorem ambient_physicalNumerator_uniform_twoTerm
    (profile : PeriodicSimpleRootProfile) (K : ℝ) (hK : 0 ≤ K) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ f : ℝ × ℝ → ℝ, ∀ df : ℝ → ℝ,
          IsUnitBoundedLipschitz f → Continuous df →
          (∀ s, |df s| ≤ 1) →
          (∀ s h : ℝ,
            |f (s, h) - f (s, 0) - h * df s| ≤ K * h ^ 2) →
          |(physicalWeightedNumerator profile f ε -
            ε * sheetWeightedCoefficient profile f -
            ε ^ 2 * rootWeightedCoefficient profile f) / ε ^ 2| < η := by
  obtain ⟨ρ, hρ, hρupper, hroot⟩ :=
    exists_literal_root_union_uniformBL_secondOrder_limit profile
  intro η hη
  have hηthird : 0 < η / 3 := by positivity
  have hs := physical_weighted_sheet_uniform_firstVariation profile K hK hηthird
  have hr := hroot (η / 3) hηthird
  have hc := profileClassPhysicalCemetery_uniform_secondOrder profile hρ hηthird
  filter_upwards [self_mem_nhdsWithin, hs, hr, hc] with ε hε hsε hrε hcε
  change 0 < ε at hε
  intro f df hBL hdf hdfbound hTaylor
  let sheet := standardGaussianNormalizingConstant 2 *
    ∫ z in profileClassSheetStrip,
      profileClassDensity profile ε z * f z ∂volume
  let root := standardGaussianNormalizingConstant 2 *
    ∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
      profileClassRootBox profile ρ r n,
      profileClassDensity profile ε z * f z ∂volume
  let cem := standardGaussianNormalizingConstant 2 *
    ∫ z in (profileClassPhysicalRegion profile ρ)ᶜ,
      profileClassDensity profile ε z * f z ∂volume
  have hsplit : physicalWeightedNumerator profile f ε = sheet + root + cem := by
    unfold physicalWeightedNumerator sheet root cem
    rw [profileClass_weighted_integral_eq_threePieces profile hρupper.le
      (test := f) hBL.2.continuous hBL.1]
    ring
  have hsheet : |(sheet - ε * sheetWeightedCoefficient profile f) / ε ^ 2| < η / 3 :=
    hsε f df hBL hdf hdfbound hTaylor
  have hroot : |root / ε ^ 2 - rootWeightedCoefficient profile f| < η / 3 :=
    hrε f hBL
  have hcem : |cem / ε ^ 2| < η / 3 := by
    simpa only [Real.norm_eq_abs] using hcε f hBL.2.continuous hBL.1
  rw [hsplit]
  have heq : (sheet + root + cem -
      ε * sheetWeightedCoefficient profile f -
      ε ^ 2 * rootWeightedCoefficient profile f) / ε ^ 2 =
      (sheet - ε * sheetWeightedCoefficient profile f) / ε ^ 2 +
        (root / ε ^ 2 - rootWeightedCoefficient profile f) +
        cem / ε ^ 2 := by field_simp [ne_of_gt hε]; ring
  rw [heq]
  calc
    |(sheet - ε * sheetWeightedCoefficient profile f) / ε ^ 2 +
        (root / ε ^ 2 - rootWeightedCoefficient profile f) +
        cem / ε ^ 2| ≤
      |(sheet - ε * sheetWeightedCoefficient profile f) / ε ^ 2| +
        |root / ε ^ 2 - rootWeightedCoefficient profile f| +
        |cem / ε ^ 2| := by
          have h₁ := abs_add_le
            ((sheet - ε * sheetWeightedCoefficient profile f) / ε ^ 2)
            (root / ε ^ 2 - rootWeightedCoefficient profile f)
          have h₂ := abs_add_le
            ((sheet - ε * sheetWeightedCoefficient profile f) / ε ^ 2 +
              (root / ε ^ 2 - rootWeightedCoefficient profile f))
            (cem / ε ^ 2)
          linarith
    _ < η := by linarith

/-- Exact ambient test class for the common-modulus uniform theorem. -/
structure CommonTaylorUnitBL (K : ℝ) where
  test : ℝ × ℝ → ℝ
  normalTrace : ℝ → ℝ
  unitBL : IsUnitBoundedLipschitz test
  continuousTrace : Continuous normalTrace
  traceBound : ∀ s, |normalTrace s| ≤ 1
  taylor : ∀ s h : ℝ,
    |test (s, h) - test (s, 0) - h * normalTrace s| ≤ K * h ^ 2

/-- The literal whole-plane periodic-profile posterior has a uniform first
variation on ambient unit BL tests with one shared quadratic normal Taylor
constant. The first correction is the physical root functional divided by
the sheet evidence coefficient, with the evidence normalization term. -/
theorem profileClassPhysicalPosterior_ambient_commonTaylor_uniform_firstVariation
    (profile : PeriodicSimpleRootProfile) (K : ℝ) (hK : 0 ≤ K)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ f : ℝ × ℝ → ℝ, ∀ df : ℝ → ℝ,
        IsUnitBoundedLipschitz f → Continuous df →
        (∀ s, |df s| ≤ 1) →
        (∀ s h : ℝ,
          |f (s, h) - f (s, 0) - h * df s| ≤ K * h ^ 2) →
        |((profileClassPhysicalPosteriorExpectation profile ε f -
            sheetWeightedCoefficient profile f /
              profileSheetFirstCoefficient profile) / ε -
          (rootWeightedCoefficient profile f /
              profileSheetFirstCoefficient profile -
            (∑' i : RootLabel profile, isolatedCellCoefficient profile i) *
              sheetWeightedCoefficient profile f /
              profileSheetFirstCoefficient profile ^ 2))| < η := by
  let ι := CommonTaylorUnitBL K
  let num : ℝ → ι → ℝ := fun ε i =>
    physicalWeightedNumerator profile i.test ε
  let N : ι → ℝ := fun i => sheetWeightedCoefficient profile i.test
  let B : ι → ℝ := fun i => rootWeightedCoefficient profile i.test
  let L := profileSheetFirstCoefficient profile
  let A := ∑' i : RootLabel profile, isolatedCellCoefficient profile i
  let M := profileFirstVariationCommonCoefficientBound profile
  have hcoeff : ∀ i : ι, |N i| ≤ M ∧ |B i| ≤ M := by
    intro i
    exact profile_firstVariation_coefficients_common_bound profile i.unitBL
  have hN : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i : ι, |(num ε i - ε * N i - ε ^ 2 * B i) / ε ^ 2| < δ := by
    intro δ hδ
    filter_upwards [ambient_physicalNumerator_uniform_twoTerm profile K hK δ hδ]
      with ε hε i
    exact hε i.test i.normalTrace i.unitBL i.continuousTrace
      i.traceBound i.taylor
  have h := uniform_normalization_of_uniform_remainder
    (profileClassFullEvidence profile) num N B L A M
    (profileSheetFirstCoefficient_pos profile)
    (profileFirstVariationCommonCoefficientBound_nonneg profile)
    hcoeff (profileClassFullEvidence_firstOrder profile)
    (profileClassFullEvidence_unconditional_twoTerm profile).2 hN hη
  filter_upwards [h] with ε hε f df hBL hdf hdfbound hTaylor
  have hi := hε (⟨f, df, hBL, hdf, hdfbound, hTaylor⟩ : ι)
  change |((num ε (⟨f, df, hBL, hdf, hdfbound, hTaylor⟩ : ι) /
      profileClassFullEvidence profile ε -
      N (⟨f, df, hBL, hdf, hdfbound, hTaylor⟩ : ι) / L) / ε -
      (B (⟨f, df, hBL, hdf, hdfbound, hTaylor⟩ : ι) / L -
        A * N (⟨f, df, hBL, hdf, hdfbound, hTaylor⟩ : ι) / L ^ 2))| < η at hi
  rw [profileClassPhysicalPosteriorExpectation_normalized]
  simpa only [num, N, B, L, A, physicalWeightedNumerator] using hi

end
end VPSP.N3ProfileAmbientUniformPosteriorFirstVariation20260927

#print axioms VPSP.N3ProfileAmbientUniformPosteriorFirstVariation20260927.ambient_physicalNumerator_uniform_twoTerm
#print axioms VPSP.N3ProfileAmbientUniformPosteriorFirstVariation20260927.profileClassPhysicalPosterior_ambient_commonTaylor_uniform_firstVariation
