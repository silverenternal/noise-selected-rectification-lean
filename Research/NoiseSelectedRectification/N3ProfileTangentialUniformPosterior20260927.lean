import Research.NoiseSelectedRectification.N3ProfileTangentialSheetL1Variation20260927
import Research.NoiseSelectedRectification.N3ProfileCemeteryUniformSecondOrder20260927
import Research.NoiseSelectedRectification.N3ProfileRootUniformBLComparison20260927

/-! Uniform first variation of the actual physical posterior on tangential
unit bounded-Lipschitz observables. -/

namespace VPSP.N3ProfileTangentialUniformPosterior20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.N3ProfileTangentialSheetL1Variation20260927
open VPSP.N3ProfileCemeteryUniformSecondOrder20260927
open VPSP.N3ProfileRootUniformBLComparison20260927
open VPSP.N3ProfileUniformFirstVariationCoefficientBounds20260927
open VPSP.N3UniformPosteriorVariationAlgebra20260927
open VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

private theorem tangential_sheet_exact
    (profile : PeriodicSimpleRootProfile) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hbound : ∀ s, ‖φ s‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    (standardGaussianNormalizingConstant 2 *
        ∫ z in profileClassSheetStrip,
          profileClassDensity profile ε z * φ z.1 ∂volume -
      ε * sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1)) / ε ^ 2 =
      standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ,
          profileSheetDifferenceQuotient profile ε p * φ p.1 ∂volume := by
  let f : ℝ × ℝ → ℝ := fun z => φ z.1
  have hs : Integrable (weightedSheetDensity profile f ε) volume := by
    unfold weightedSheetDensity
    apply (integrable_sheetScaledDensity profile ε).mul_bdd
    · exact (hφ.comp continuous_fst).aestronglyMeasurable
    · filter_upwards with p
      exact hbound p.1
  have hl : Integrable (weightedSheetLimit profile f) volume := by
    unfold weightedSheetLimit
    apply (integrable_sheetLimit profile).mul_bdd
    · exact (hφ.comp continuous_fst).aestronglyMeasurable
    · filter_upwards with p
      exact hbound p.1
  have hq : (∫ p : ℝ × ℝ,
      profileSheetDifferenceQuotient profile ε p * φ p.1 ∂volume) =
      ((∫ p : ℝ × ℝ, weightedSheetDensity profile f ε p ∂volume) -
        ∫ p : ℝ × ℝ, weightedSheetLimit profile f p ∂volume) / ε := by
    have hp : (fun p : ℝ × ℝ =>
        profileSheetDifferenceQuotient profile ε p * φ p.1) =
        fun p => (weightedSheetDensity profile f ε p -
          weightedSheetLimit profile f p) / ε := by
      funext p
      simp only [profileSheetDifferenceQuotient, weightedSheetDensity,
        weightedSheetLimit, f]
      field_simp [ne_of_gt hε]
    rw [hp, integral_div, integral_sub hs hl]
  have hdensity : ∀ z : ℝ × ℝ,
      profileClassDensity profile ε z = profilePhysicalDensity profile ε z := by
    intro z
    unfold profileClassDensity profilePhysicalDensity
      VPSP.P2ProfileGaussianDensity.gaussianPrior
    congr 1
    ring
  simp only [hdensity]
  change (standardGaussianNormalizingConstant 2 *
      ∫ z in profileOpenSheetTube,
        profilePhysicalDensity profile ε z * f z ∂volume -
      ε * sheetWeightedCoefficient profile f) / ε ^ 2 = _
  rw [physicalSheetWeightedMass_eq_scaled profile f hε]
  unfold sheetWeightedCoefficient
  rw [hq]
  field_simp [ne_of_gt hε]

/-- The actual normalized numerator has one second-order remainder bound
for all tangential tests whose physical extension is unit bounded-Lipschitz. -/
theorem tangential_physicalNumerator_uniform_twoTerm
    (profile : PeriodicSimpleRootProfile) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ φ : ℝ → ℝ, Continuous φ →
          IsUnitBoundedLipschitz (fun z : ℝ × ℝ => φ z.1) →
          |(physicalWeightedNumerator profile (fun z => φ z.1) ε -
            ε * sheetWeightedCoefficient profile (fun z => φ z.1) -
            ε ^ 2 * rootWeightedCoefficient profile (fun z => φ z.1)) /
            ε ^ 2| < η := by
  obtain ⟨ρ, hρ, hρupper, hroot⟩ :=
    exists_literal_root_union_uniformBL_secondOrder_limit profile
  intro η hη
  have hηthird : 0 < η / 3 := by positivity
  have hs := profileSheetDifferenceQuotient_tangential_uniform profile
    (by have := standardGaussianNormalizingConstant_pos 2; positivity :
      0 < η / (3 * standardGaussianNormalizingConstant 2))
  have hr := hroot (η / 3) hηthird
  have hc := profileClassPhysicalCemetery_uniform_secondOrder profile hρ hηthird
  filter_upwards [self_mem_nhdsWithin, hs, hr, hc] with ε hε hsε hrε hcε
  change 0 < ε at hε
  intro φ hφ hBL
  have hb : ∀ s, ‖φ s‖ ≤ 1 := fun s => hBL.1 (s, 0)
  let f : ℝ × ℝ → ℝ := fun z => φ z.1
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
      (test := f) (by exact hφ.comp continuous_fst) (by exact hBL.1)]
    ring
  have hsheet : |(sheet - ε * sheetWeightedCoefficient profile f) / ε ^ 2| < η / 3 := by
    rw [tangential_sheet_exact profile φ hφ hb hε]
    rw [abs_mul, abs_of_pos (standardGaussianNormalizingConstant_pos 2)]
    have h := mul_lt_mul_of_pos_left (hsε φ hφ hb)
      (standardGaussianNormalizingConstant_pos 2)
    have heq : standardGaussianNormalizingConstant 2 *
        (η / (3 * standardGaussianNormalizingConstant 2)) = η / 3 := by
      field_simp [ne_of_gt (standardGaussianNormalizingConstant_pos 2)]
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos
      (standardGaussianNormalizingConstant_pos 2), heq] using h
  have hroot : |root / ε ^ 2 - rootWeightedCoefficient profile f| < η / 3 :=
    hrε f hBL
  have hcem : |cem / ε ^ 2| < η / 3 :=
    hcε f (hφ.comp continuous_fst) hBL.1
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

/-- A uniform numerator remainder and the scalar evidence expansion yield a
uniform normalized first variation, provided both coefficients share a bound. -/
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

/-- The actual periodic-profile posterior has its first correction uniformly
on tangential unit bounded-Lipschitz tests. -/
theorem profileClassPhysicalPosterior_tangential_uniform_firstVariation
    (profile : PeriodicSimpleRootProfile) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ φ : ℝ → ℝ, Continuous φ →
        IsUnitBoundedLipschitz (fun z : ℝ × ℝ => φ z.1) →
        |((profileClassPhysicalPosteriorExpectation profile ε
              (fun z : ℝ × ℝ => φ z.1) -
            sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
              profileSheetFirstCoefficient profile) / ε -
          (rootWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
              profileSheetFirstCoefficient profile -
            (∑' i : RootLabel profile, isolatedCellCoefficient profile i) *
              sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
              profileSheetFirstCoefficient profile ^ 2))| < η := by
  let ι := {φ : ℝ → ℝ // Continuous φ ∧
    IsUnitBoundedLipschitz (fun z : ℝ × ℝ => φ z.1)}
  let num : ℝ → ι → ℝ := fun ε i =>
    physicalWeightedNumerator profile (fun z : ℝ × ℝ => i.1 z.1) ε
  let N : ι → ℝ := fun i =>
    sheetWeightedCoefficient profile (fun z : ℝ × ℝ => i.1 z.1)
  let B : ι → ℝ := fun i =>
    rootWeightedCoefficient profile (fun z : ℝ × ℝ => i.1 z.1)
  let L := profileSheetFirstCoefficient profile
  let A := ∑' i : RootLabel profile, isolatedCellCoefficient profile i
  let M := profileFirstVariationCommonCoefficientBound profile
  have hcoeff : ∀ i : ι, |N i| ≤ M ∧ |B i| ≤ M := by
    intro i
    exact profile_firstVariation_coefficients_common_bound profile i.2.2
  have hN : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i : ι, |(num ε i - ε * N i - ε ^ 2 * B i) / ε ^ 2| < δ := by
    intro δ hδ
    filter_upwards [tangential_physicalNumerator_uniform_twoTerm profile δ hδ]
      with ε hε i
    exact hε i.1 i.2.1 i.2.2
  have h := uniform_normalization_of_uniform_remainder
    (profileClassFullEvidence profile) num N B L A M
    (profileSheetFirstCoefficient_pos profile)
    (profileFirstVariationCommonCoefficientBound_nonneg profile)
    hcoeff (profileClassFullEvidence_firstOrder profile)
    (profileClassFullEvidence_unconditional_twoTerm profile).2 hN hη
  filter_upwards [h] with ε hε φ hφ hBL
  have hi := hε (⟨φ, hφ, hBL⟩ : ι)
  change |((num ε (⟨φ, hφ, hBL⟩ : ι) /
      profileClassFullEvidence profile ε - N (⟨φ, hφ, hBL⟩ : ι) / L) / ε -
      (B (⟨φ, hφ, hBL⟩ : ι) / L -
        A * N (⟨φ, hφ, hBL⟩ : ι) / L ^ 2))| < η at hi
  rw [profileClassPhysicalPosteriorExpectation_normalized]
  simpa only [num, N, B, L, A, physicalWeightedNumerator] using hi

end
end VPSP.N3ProfileTangentialUniformPosterior20260927

#print axioms VPSP.N3ProfileTangentialUniformPosterior20260927.tangential_physicalNumerator_uniform_twoTerm
#print axioms VPSP.N3ProfileTangentialUniformPosterior20260927.profileClassPhysicalPosterior_tangential_uniform_firstVariation
