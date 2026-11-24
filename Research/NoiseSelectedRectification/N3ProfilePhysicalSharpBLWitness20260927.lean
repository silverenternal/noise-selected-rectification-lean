import Research.NoiseSelectedRectification.N3ProfileWeightedPhysicalTwoTerm20260927

/-! A concrete bounded-Lipschitz observable that detects the physical
root-layer mass at exactly first order in the genuine full-plane posterior. -/

namespace VPSP.N3ProfilePhysicalSharpBLWitness20260927

open Filter Topology MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

def arctanNormalTest (z : ℝ × ℝ) : ℝ := Real.arctan z.2 / 2

theorem arctanNormalTest_bound (z : ℝ × ℝ) :
    ‖arctanNormalTest z‖ ≤ 1 := by
  have hupper := Real.arctan_lt_pi_div_two z.2
  have hlower := Real.neg_pi_div_two_lt_arctan z.2
  have hpi := Real.pi_le_four
  unfold arctanNormalTest
  rw [Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith

theorem arctan_lipschitz : LipschitzWith 1 Real.arctan := by
  apply lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan
  intro x
  rw [Real.deriv_arctan]
  have hden : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hfrac : 0 ≤ 1 / (1 + x ^ 2) := by positivity
  have hle : 1 / (1 + x ^ 2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact_mod_cast (show ‖1 / (1 + x ^ 2)‖ ≤ (1 : ℝ) by
    rw [Real.norm_eq_abs, abs_of_nonneg hfrac]
    exact hle)

theorem arctanNormalTest_unitBL : IsUnitBoundedLipschitz arctanNormalTest := by
  constructor
  · exact arctanNormalTest_bound
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have harc := arctan_lipschitz.dist_le_mul x.2 y.2
    change dist (Real.arctan x.2 / 2) (Real.arctan y.2 / 2) ≤
      (1 : ℝ) * dist x y
    rw [one_mul]
    rw [Real.dist_eq, show Real.arctan x.2 / 2 - Real.arctan y.2 / 2 =
      (Real.arctan x.2 - Real.arctan y.2) / 2 by ring, abs_div]
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hprod : dist x.2 y.2 ≤ dist x y := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have hhalf : |Real.arctan x.2 - Real.arctan y.2| / 2 ≤
      dist x.2 y.2 := by
      rw [Real.dist_eq] at harc
      simpa using (div_le_self (by positivity : 0 ≤
        |Real.arctan x.2 - Real.arctan y.2|) (by norm_num : (1 : ℝ) ≤ 2)).trans harc
    exact hhalf.trans hprod

theorem arctanNormalTest_normal_lipschitz (s h : ℝ) :
    |arctanNormalTest (s, h) - arctanNormalTest (s, 0)| ≤
      (1 / 2 : ℝ) * |h| := by
  have harc := arctan_lipschitz.dist_le_mul h 0
  simp only [NNReal.coe_one, one_mul, Real.dist_eq,
    sub_zero, Real.arctan_zero] at harc
  unfold arctanNormalTest
  simp only [Real.arctan_zero, zero_div, sub_zero]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem arctanNormalTest_normal_deriv (s : ℝ) :
    HasDerivAt (fun h : ℝ => arctanNormalTest (s, h)) (1 / 2) 0 := by
  have h := (Real.hasDerivAt_arctan (0 : ℝ)).div_const (2 : ℝ)
  simpa [arctanNormalTest] using h

theorem arctanNormalTest_sheetCoefficient_zero
    (profile : PeriodicSimpleRootProfile) :
    sheetWeightedCoefficient profile arctanNormalTest = 0 := by
  simp [sheetWeightedCoefficient, weightedSheetLimit, arctanNormalTest]

theorem arctanNormalTest_rootCoefficient
    (profile : PeriodicSimpleRootProfile) :
    rootWeightedCoefficient profile arctanNormalTest =
      (Real.pi / 8) *
        (∑' i : RootLabel profile, isolatedCellCoefficient profile i) := by
  unfold rootWeightedCoefficient arctanNormalTest
  simp only [Real.arctan_one]
  have hsum := (summable_isolatedCellCoefficient profile).tsum_mul_right
    (Real.pi / 8)
  convert hsum using 1
  · congr 1
    funext i
    ring
  · ring

/-- An explicit unit bounded-Lipschitz witness sees the true root-layer
fraction at its exact first-order scale. -/
theorem arctanNormalTest_posterior_sharp_firstOrder
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ =>
      profileClassPhysicalPosteriorExpectation profile ε arctanNormalTest / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi / 8) *
        (∑' i : RootLabel profile, isolatedCellCoefficient profile i) /
          profileSheetFirstCoefficient profile)) := by
  have hvar := profileClassPhysicalPosterior_firstVariation
    profile arctanNormalTest (fun _ => (1 / 2 : ℝ))
    (by unfold arctanNormalTest; fun_prop)
    continuous_const arctanNormalTest_unitBL.1
    (D := 1 / 2)
    (by intro s; norm_num)
    arctanNormalTest_normal_lipschitz
    arctanNormalTest_normal_deriv
  simpa [arctanNormalTest_sheetCoefficient_zero profile,
    arctanNormalTest_rootCoefficient profile] using hvar

def arctanBLWitnessRate (profile : PeriodicSimpleRootProfile) : ℝ :=
  (Real.pi / 8) *
    (∑' i : RootLabel profile, isolatedCellCoefficient profile i) /
      profileSheetFirstCoefficient profile

theorem arctanBLWitnessRate_pos (profile : PeriodicSimpleRootProfile) :
    0 < arctanBLWitnessRate profile := by
  unfold arctanBLWitnessRate
  exact div_pos (mul_pos (by positivity : 0 < Real.pi / 8)
    (isolatedTotalCoefficient_pos profile))
    (profileSheetFirstCoefficient_pos profile)

/-- A concrete, strictly positive order-ε lower bound for the discrepancy
detected by one certified unit bounded-Lipschitz observable. -/
theorem arctanNormalTest_eventual_linear_lower
    (profile : PeriodicSimpleRootProfile) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      arctanBLWitnessRate profile / 2 * ε ≤
        |profileClassPhysicalPosteriorExpectation profile ε arctanNormalTest| := by
  have hlim : Tendsto (fun ε : ℝ =>
      profileClassPhysicalPosteriorExpectation profile ε arctanNormalTest / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (arctanBLWitnessRate profile)) := by
    exact arctanNormalTest_posterior_sharp_firstOrder profile
  have hK := arctanBLWitnessRate_pos profile
  have hev := hlim.eventually (isOpen_Ioi.mem_nhds (show
    arctanBLWitnessRate profile / 2 < arctanBLWitnessRate profile by linarith))
  filter_upwards [self_mem_nhdsWithin, hev] with ε hε hrate
  change 0 < ε at hε
  have hstrict : arctanBLWitnessRate profile / 2 * ε <
      profileClassPhysicalPosteriorExpectation profile ε arctanNormalTest :=
    (lt_div_iff₀ hε).mp hrate
  exact hstrict.le.trans (le_abs_self _)

/-- Any function dominating all actual posterior versus limiting-sheet unit
BL test discrepancies must be at least linear in ε. This applies in
particular to the usual dual bounded-Lipschitz distance wherever defined. -/
theorem every_unitBL_envelope_eventual_linear_lower
    (profile : PeriodicSimpleRootProfile) (bound : ℝ → ℝ)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ test : ℝ × ℝ → ℝ,
      IsUnitBoundedLipschitz test →
      |profileClassPhysicalPosteriorExpectation profile ε test -
        ∫ s : ℝ, profileSheetProbabilityDensity profile s * test (s, 0) ∂volume| ≤
        bound ε) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      arctanBLWitnessRate profile / 2 * ε ≤ bound ε := by
  have hzero : (∫ s : ℝ,
      profileSheetProbabilityDensity profile s * arctanNormalTest (s, 0) ∂volume) =
      0 := by
    simp [arctanNormalTest]
  filter_upwards [self_mem_nhdsWithin,
    arctanNormalTest_eventual_linear_lower profile] with ε hε hlower
  change 0 < ε at hε
  have hdom := hbound ε hε arctanNormalTest arctanNormalTest_unitBL
  rw [hzero, sub_zero] at hdom
  exact hlower.trans hdom

#print axioms VPSP.N3ProfilePhysicalSharpBLWitness20260927.arctanNormalTest_eventual_linear_lower
#print axioms VPSP.N3ProfilePhysicalSharpBLWitness20260927.every_unitBL_envelope_eventual_linear_lower

#print axioms VPSP.N3ProfilePhysicalSharpBLWitness20260927.arctanNormalTest_unitBL
#print axioms VPSP.N3ProfilePhysicalSharpBLWitness20260927.arctanNormalTest_posterior_sharp_firstOrder

end
end VPSP.N3ProfilePhysicalSharpBLWitness20260927
