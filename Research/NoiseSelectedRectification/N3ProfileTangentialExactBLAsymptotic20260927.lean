import Research.NoiseSelectedRectification.N3ProfileTangentialUniformPosterior20260927

/-! A uniform first variation upgrades to an exact first-order dual
bounded-Lipschitz norm, for the literal tangential posterior marginal. -/

namespace VPSP.N3ProfileTangentialExactBLAsymptotic20260927

open Filter Topology Set MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.N3ProfileUniformFirstVariationCoefficientBounds20260927
open VPSP.N3ProfileTangentialUniformPosterior20260927
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

def UnitTangentialBL :=
  {φ : ℝ → ℝ // Continuous φ ∧
    IsUnitBoundedLipschitz (fun z : ℝ × ℝ => φ z.1)}

private theorem unitTangentialBL_nonempty : Nonempty UnitTangentialBL := by
  refine ⟨⟨fun _ => 0, continuous_const, ?_⟩⟩
  constructor
  · intro z; simp
  · intro z w; simp

def firstCorrection (profile : PeriodicSimpleRootProfile)
    (φ : UnitTangentialBL) : ℝ :=
  rootWeightedCoefficient profile (fun z : ℝ × ℝ => φ.1 z.1) /
      profileSheetFirstCoefficient profile -
    (∑' i : RootLabel profile, isolatedCellCoefficient profile i) *
      sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ.1 z.1) /
      profileSheetFirstCoefficient profile ^ 2

private def scaledError (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) (φ : UnitTangentialBL) : ℝ :=
  (profileClassPhysicalPosteriorExpectation profile ε
      (fun z : ℝ × ℝ => φ.1 z.1) -
    sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ.1 z.1) /
      profileSheetFirstCoefficient profile) / ε

private theorem firstCorrection_bdd (profile : PeriodicSimpleRootProfile) :
    BddAbove (Set.range (fun φ : UnitTangentialBL => |firstCorrection profile φ|)) := by
  let L := profileSheetFirstCoefficient profile
  let A := ∑' i : RootLabel profile, isolatedCellCoefficient profile i
  have hL : 0 < L := profileSheetFirstCoefficient_pos profile
  have hA : 0 ≤ A := by
    exact tsum_nonneg fun i => (isolatedCellCoefficient_pos profile i).le
  refine ⟨A / L + A / L, ?_⟩
  rintro x ⟨φ, rfl⟩
  rcases profile_firstVariation_coefficients_unitBL_bounded profile φ.2.2
    with ⟨hsheet, hroot⟩
  dsimp [firstCorrection]
  have h1 : |rootWeightedCoefficient profile
      (fun z : ℝ × ℝ => φ.1 z.1) / L| ≤ A / L := by
    rw [abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right hroot hL.le
  have h2 : |A * sheetWeightedCoefficient profile
      (fun z : ℝ × ℝ => φ.1 z.1) / L ^ 2| ≤ A / L := by
    rw [abs_div, abs_mul, abs_of_nonneg hA, abs_of_pos (sq_pos_of_pos hL)]
    apply (div_le_iff₀ (sq_pos_of_pos hL)).2
    have := mul_le_mul_of_nonneg_left hsheet hA
    dsimp [L] at *
    calc
      A * |sheetWeightedCoefficient profile
          (fun z : ℝ × ℝ => φ.1 z.1)| ≤ A * L := this
      _ = A / L * L ^ 2 := by field_simp
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private theorem uniform_scaledError (profile : PeriodicSimpleRootProfile)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ φ : UnitTangentialBL,
        |scaledError profile ε φ - firstCorrection profile φ| < η := by
  filter_upwards [profileClassPhysicalPosterior_tangential_uniform_firstVariation
    profile η hη] with ε hε φ
  exact hε φ.1 φ.2.1 φ.2.2

/-- The exact dual BL norm of the signed first correction. -/
def tangentialFirstCorrectionBLNorm (profile : PeriodicSimpleRootProfile) : ℝ :=
  sSup (Set.range (fun φ : UnitTangentialBL => |firstCorrection profile φ|))

/-- The actual finite-noise tangential BL distance from its sheet law. -/
def tangentialPhysicalBLDistance (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) : ℝ :=
  sSup (Set.range (fun φ : UnitTangentialBL =>
    |profileClassPhysicalPosteriorExpectation profile ε
        (fun z : ℝ × ℝ => φ.1 z.1) -
      sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ.1 z.1) /
        profileSheetFirstCoefficient profile|))

theorem tangentialPhysicalBLDistance_scaled_limit
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ => tangentialPhysicalBLDistance profile ε / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (tangentialFirstCorrectionBLNorm profile)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [self_mem_nhdsWithin,
    uniform_scaledError profile (η / 2) (by positivity)] with ε hε hunif
  change 0 < ε at hε
  letI : Nonempty UnitTangentialBL := unitTangentialBL_nonempty
  let B : Set ℝ := Set.range (fun φ : UnitTangentialBL =>
    |firstCorrection profile φ|)
  let D : Set ℝ := Set.range (fun φ : UnitTangentialBL =>
    |profileClassPhysicalPosteriorExpectation profile ε
        (fun z : ℝ × ℝ => φ.1 z.1) -
      sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ.1 z.1) /
        profileSheetFirstCoefficient profile|)
  have hBne : B.Nonempty := Set.range_nonempty _
  have hDne : D.Nonempty := Set.range_nonempty _
  have hBbd : BddAbove B := firstCorrection_bdd profile
  have hpoint (φ : UnitTangentialBL) :
      abs (|profileClassPhysicalPosteriorExpectation profile ε
          (fun z : ℝ × ℝ => φ.1 z.1) -
        sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ.1 z.1) /
          profileSheetFirstCoefficient profile| / ε -
        |firstCorrection profile φ|) < η / 2 := by
    have hh := hunif φ
    dsimp [scaledError] at hh
    have h := (abs_abs_sub_abs_le_abs_sub _ _).trans_lt hh
    simpa only [abs_div, abs_of_pos hε] using h
  have hDbd : BddAbove D := by
    refine ⟨ε * (sSup B + η / 2), ?_⟩
    rintro d ⟨φ, rfl⟩
    have hφ := hpoint φ
    have hb : |firstCorrection profile φ| ≤ sSup B :=
      le_csSup hBbd ⟨φ, rfl⟩
    have hdiv : |profileClassPhysicalPosteriorExpectation profile ε
        (fun z : ℝ × ℝ => φ.1 z.1) -
      sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ.1 z.1) /
        profileSheetFirstCoefficient profile| / ε ≤ sSup B + η / 2 := by
      have := (abs_lt.mp hφ).2
      linarith
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hdiv
  have hupper : sSup D / ε ≤ sSup B + η / 2 := by
    apply (div_le_iff₀ hε).2
    exact csSup_le hDne (by
      rintro d ⟨φ, rfl⟩
      have hφ := hpoint φ
      have hb : |firstCorrection profile φ| ≤ sSup B :=
        le_csSup hBbd ⟨φ, rfl⟩
      have hdiv : |profileClassPhysicalPosteriorExpectation profile ε
          (fun z : ℝ × ℝ => φ.1 z.1) -
        sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ.1 z.1) /
          profileSheetFirstCoefficient profile| / ε ≤ sSup B + η / 2 := by
        have := (abs_lt.mp hφ).2
        linarith
      exact (div_le_iff₀ hε).mp hdiv)
  have hlower : sSup B ≤ sSup D / ε + η / 2 := by
    apply csSup_le hBne
    rintro b ⟨φ, rfl⟩
    have hφ := hpoint φ
    have hd : |profileClassPhysicalPosteriorExpectation profile ε
        (fun z : ℝ × ℝ => φ.1 z.1) -
      sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ.1 z.1) /
        profileSheetFirstCoefficient profile| ≤ sSup D :=
      le_csSup hDbd ⟨φ, rfl⟩
    have hdiv := (div_le_div_of_nonneg_right hd hε.le)
    have := (abs_lt.mp hφ).1
    linarith
  change |sSup D / ε - sSup B| < η
  rw [abs_lt]
  constructor <;> linarith

end
end VPSP.N3ProfileTangentialExactBLAsymptotic20260927

#print axioms VPSP.N3ProfileTangentialExactBLAsymptotic20260927.tangentialPhysicalBLDistance_scaled_limit
