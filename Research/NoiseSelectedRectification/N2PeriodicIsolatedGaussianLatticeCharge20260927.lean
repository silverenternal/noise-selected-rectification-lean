import Research.NoiseSelectedRectification.N2PeriodicIsolatedCanonicalGridGeometry20260927
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail

/-! Gaussian small-ball estimates on the literal periodic isolated integer grid. -/
namespace VPSP.N2PeriodicIsolatedGaussianLatticeCharge20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.N2PeriodicIsolatedCanonicalGridGeometry20260927
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.N2GenericCommonFrameIncidenceCharge20260927
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion

noncomputable section

/-- On a radius-1/4 neighborhood of an isolated integer root, the Gaussian
PDF is bounded by the existing summable branch-position budget. -/
theorem gaussianPDFReal_le_isolatedBudget_of_mem_ball
    (i : ℕ) {x : ℝ}
    (hx : x ∈ Metric.ball (periodicIsolatedIndex i : ℝ) (1 / 4 : ℝ)) :
    gaussianPDFReal 0 1 x ≤
      (gaussianPDFReal 0 1 0 * Real.exp (1 / 32 : ℝ)) *
        periodicIsolatedGaussianBudget i := by
  have habs : |x - (periodicIsolatedIndex i : ℝ)| ≤ 1 / 4 := by
    have h := (Metric.mem_ball.mp hx)
    simpa [Real.dist_eq] using h.le
  have hdiff_sq : (x - (periodicIsolatedIndex i : ℝ)) ^ 2 ≤ 1 / 16 := by
    have hsquare := (sq_le_sq₀ (abs_nonneg (x - (periodicIsolatedIndex i : ℝ)))
      (by norm_num : 0 ≤ (1 / 4 : ℝ))).mpr habs
    rw [sq_abs] at hsquare
    norm_num at hsquare ⊢
    exact hsquare
  have hxsq : (periodicIsolatedIndex i : ℝ) ^ 2 ≤ 2 * x ^ 2 + 1 / 8 := by
    nlinarith [sq_nonneg (x + (x - (periodicIsolatedIndex i : ℝ)))]
  have hexp : Real.exp (-x ^ 2 / 2) ≤
      Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i := by
    unfold periodicIsolatedGaussianBudget
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpdf : gaussianPDFReal 0 1 x =
      gaussianPDFReal 0 1 0 * Real.exp (-x ^ 2 / 2) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div,
      Real.exp_zero, mul_one]
  rw [hpdf]
  exact (mul_le_mul_of_nonneg_left hexp
    (gaussianPDFReal_nonneg 0 1 0)).trans_eq (by ring)

/-- The Gaussian mass of one small lattice interval is its length times the
verified summable branch-position envelope. -/
theorem gaussianReal_isolated_ball_le_budget
    (i : ℕ) {r : ℝ} (_hr : 0 < r) (hrsmall : r ≤ 1 / 4) :
    (gaussianReal 0 1) (Metric.ball (periodicIsolatedIndex i : ℝ) r) ≤
      ENNReal.ofReal
        ((2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          periodicIsolatedGaussianBudget i) * r) := by
  let S := Metric.ball (periodicIsolatedIndex i : ℝ) r
  let B := (gaussianPDFReal 0 1 0 * Real.exp (1 / 32 : ℝ)) *
    periodicIsolatedGaussianBudget i
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg
      (mul_nonneg (gaussianPDFReal_nonneg 0 1 0) (Real.exp_nonneg _))
      (periodicIsolatedGaussianBudget_nonneg i)
  have hsubset : S ⊆ Metric.ball (periodicIsolatedIndex i : ℝ) (1 / 4 : ℝ) := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le hrsmall)
  have hvol : (volume : Measure ℝ) S = ENNReal.ofReal (2 * r) := by
    dsimp [S]
    rw [Real.volume_ball]
  rw [gaussianReal_of_var_ne_zero (μ := 0) (v := 1) (by norm_num)]
  rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
  calc
    (∫⁻ x in S, gaussianPDF 0 1 x ∂(volume : Measure ℝ)) ≤
        ∫⁻ x in S, ENNReal.ofReal B ∂(volume : Measure ℝ) := by
          apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
          intro x hx
          exact ENNReal.ofReal_mono
            (gaussianPDFReal_le_isolatedBudget_of_mem_ball i (hsubset hx))
    _ = ENNReal.ofReal B * ENNReal.ofReal (2 * r) := by
      rw [setLIntegral_const, hvol]
    _ = ENNReal.ofReal ((2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          periodicIsolatedGaussianBudget i) * r) := by
      rw [← ENNReal.ofReal_mul hB]
      congr 1
      dsimp [B]
      ring

/-- The literal integer lattice has an `O(r)` Gaussian small-ball union,
with a finite constant derived from the existing summable branch budget. -/
theorem gaussianReal_integer_grid_ballUnion_le
    {r : ℝ} (hr : 0 < r) (hrsmall : r ≤ 1 / 4) :
    (gaussianReal 0 1) (⋃ k : ℤ, Metric.ball (k : ℝ) r) ≤
      ENNReal.ofReal
        ((2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          ∑' i : ℕ, periodicIsolatedGaussianBudget i) * r) := by
  let C : ℝ := 2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32 : ℝ)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 0))
      (Real.exp_nonneg _)
  have hbudget : ∀ i, 0 ≤ periodicIsolatedGaussianBudget i :=
    periodicIsolatedGaussianBudget_nonneg
  have hsum : 0 ≤ ∑' i : ℕ, periodicIsolatedGaussianBudget i :=
    tsum_nonneg hbudget
  have hpos : ∀ i, 0 ≤ (C * periodicIsolatedGaussianBudget i) * r := by
    intro i
    exact mul_nonneg (mul_nonneg hC (hbudget i)) hr.le
  have hsummable : Summable (fun i : ℕ =>
      (C * periodicIsolatedGaussianBudget i) * r) :=
    (summable_periodicIsolatedGaussianBudget.mul_left C).mul_right r
  have hunion : (⋃ k : ℤ, Metric.ball (k : ℝ) r) =
      ⋃ i : ℕ, Metric.ball (periodicIsolatedIndex i : ℝ) r := by
    symm
    exact (Equiv.intEquivNat.symm.surjective.iUnion_comp
      (fun k : ℤ => Metric.ball (k : ℝ) r))
  rw [hunion]
  calc
    (gaussianReal 0 1)
        (⋃ i : ℕ, Metric.ball (periodicIsolatedIndex i : ℝ) r) ≤
      ∑' i : ℕ, (gaussianReal 0 1)
        (Metric.ball (periodicIsolatedIndex i : ℝ) r) :=
          measure_iUnion_le _
    _ ≤ ∑' i : ℕ,
        ENNReal.ofReal ((C * periodicIsolatedGaussianBudget i) * r) := by
          apply ENNReal.tsum_le_tsum
          intro i
          convert gaussianReal_isolated_ball_le_budget i hr hrsmall using 1
    _ = ENNReal.ofReal
        ((C * ∑' i : ℕ, periodicIsolatedGaussianBudget i) * r) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hpos hsummable]
          congr 1
          calc
            ∑' i : ℕ, C * periodicIsolatedGaussianBudget i * r =
                (∑' i : ℕ, C * periodicIsolatedGaussianBudget i) * r :=
              (summable_periodicIsolatedGaussianBudget.mul_left C).tsum_mul_right r
            _ = (C * ∑' i : ℕ, periodicIsolatedGaussianBudget i) * r := by
              rw [summable_periodicIsolatedGaussianBudget.tsum_mul_left C]
    _ = ENNReal.ofReal
        ((2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          ∑' i : ℕ, periodicIsolatedGaussianBudget i) * r) := rfl

/-- A uniform Gaussian density ceiling gives the isolated normal coordinate
at height one the same one-dimensional small-ball order. -/
theorem gaussianReal_isolated_normalBall_le
    {r : ℝ} (_hr : 0 < r) :
    (gaussianReal 0 1) (Metric.ball (1 : ℝ) r) ≤
      ENNReal.ofReal ((2 * gaussianPDFReal 0 1 0) * r) := by
  have hpdf : ∀ x : ℝ,
      gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 0 := by
    intro x
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div,
      Real.exp_zero, mul_one]
    have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
    simpa using mul_le_mul_of_nonneg_left hexp
      (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
  let S := Metric.ball (1 : ℝ) r
  have hvol : (volume : Measure ℝ) S = ENNReal.ofReal (2 * r) := by
    dsimp [S]
    rw [Real.volume_ball]
  rw [gaussianReal_of_var_ne_zero (μ := 0) (v := 1) (by norm_num)]
  rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
  calc
    (∫⁻ x in S, gaussianPDF 0 1 x ∂(volume : Measure ℝ)) ≤
        ∫⁻ x in S, ENNReal.ofReal (gaussianPDFReal 0 1 0)
          ∂(volume : Measure ℝ) := by
            apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
            intro x _
            exact ENNReal.ofReal_mono (hpdf x)
    _ = ENNReal.ofReal (gaussianPDFReal 0 1 0) *
        ENNReal.ofReal (2 * r) := by rw [setLIntegral_const, hvol]
    _ = ENNReal.ofReal ((2 * gaussianPDFReal 0 1 0) * r) := by
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 0)]
      congr 1
      ring

/-- An unconditional rank-two Gaussian prior charge of the literal
isolated-owner incidence on the original canonical selected cells. The
constant is finite and derived from the actual integer-root budget. -/
theorem periodic_actualIsolatedOwner_incidence_rankTwo
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) {r : ℝ} (hr : 0 < r) (hrsmall : r ≤ 1 / 4) :
    periodicStandardGaussianPrior.real
      (affineSheetGlobalProductCoordinate ⁻¹'
        commonFrameIncidenceTube
          (periodicSelectedRawSource hnonescape hne)
          (periodicGridOwnerTrace hnonescape hne) N r) ≤
      ((2 * gaussianPDFReal 0 1 0) *
        (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          ∑' i : ℕ, periodicIsolatedGaussianBudget i)) * r ^ 2 := by
  let Dn : ℝ := 2 * gaussianPDFReal 0 1 0
  let Dt : ℝ := 2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
    ∑' i : ℕ, periodicIsolatedGaussianBudget i
  have hDn : 0 ≤ Dn := by
    dsimp [Dn]
    exact mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 0)
  have hDt : 0 ≤ Dt := by
    dsimp [Dt]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 0))
        (Real.exp_nonneg _))
      (tsum_nonneg periodicIsolatedGaussianBudget_nonneg)
  exact periodic_isolatedOwner_incidence_rankTwo_of_lattice_bound
    hnonescape hne N r hr Dn Dt hDn hDt
    (gaussianReal_isolated_normalBall_le hr)
    (gaussianReal_integer_grid_ballUnion_le hr hrsmall)

end
end VPSP.N2PeriodicIsolatedGaussianLatticeCharge20260927

#print axioms VPSP.N2PeriodicIsolatedGaussianLatticeCharge20260927.gaussianPDFReal_le_isolatedBudget_of_mem_ball

#print axioms VPSP.N2PeriodicIsolatedGaussianLatticeCharge20260927.gaussianReal_isolated_ball_le_budget

#print axioms VPSP.N2PeriodicIsolatedGaussianLatticeCharge20260927.gaussianReal_integer_grid_ballUnion_le

#print axioms VPSP.N2PeriodicIsolatedGaussianLatticeCharge20260927.gaussianReal_isolated_normalBall_le

#print axioms VPSP.N2PeriodicIsolatedGaussianLatticeCharge20260927.periodic_actualIsolatedOwner_incidence_rankTwo
