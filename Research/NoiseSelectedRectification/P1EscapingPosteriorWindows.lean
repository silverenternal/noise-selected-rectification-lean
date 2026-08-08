import Research.NoiseSelectedRectification.P1EscapingPosteriorModel

/-!
# Local interval masses for the P1 escaping posterior

This module is the measure-theoretic bridge missing from a merely branchwise
Laplace calculation.  It packages the explicit moving intervals, proves that
the *actual* unnormalized Gaussian posterior dominates an explicit constant
on each interval, and integrates that inequality with Lebesgue measure.  It
does not yet sum disjoint intervals or prove non-tightness; those are separate
global obligations and are intentionally not asserted here.
-/

namespace VPSP.P1EscapingPosteriorWindows

open MeasureTheory ProbabilityTheory
open scoped NNReal
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P1EscapingPosteriorModel

noncomputable section

/-- The branch-specific Euclidean radius induced by the P1 noise schedule. -/
def escapingWindowRadius (a : ℝ) (N n : ℕ) : ℝ :=
  a * escapingNoise N / integerBranchSlope n

/-- The actual source interval around the `n`-th clean fibre atom. -/
def escapingWindow (a : ℝ) (N n : ℕ) : Set ℝ :=
  Set.Icc ((n : ℝ) - escapingWindowRadius a N n)
    ((n : ℝ) + escapingWindowRadius a N n)

/-- Pointwise density floor retained on the selected branch window. -/
def escapingWindowDensityLower (a : ℝ) (N n : ℕ) : ℝ :=
  (escapingPrior n * Real.exp (-(a / (Real.pi * (N : ℝ))) -
    (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2)) *
    ((Real.sqrt (2 * Real.pi * (escapingNoise N) ^ 2))⁻¹ *
      Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2))

/-- `N`- and branch-uniform positive local evidence floor for a fixed window
parameter `a`. -/
def escapingUniformWindowMass (a : ℝ) : ℝ :=
  (2 * a) * ((2 * Real.pi)⁻¹.sqrt / Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp (-(a / Real.pi) - (a / Real.pi) ^ 2 / 2) *
    Real.exp (-((a * Real.exp (a / Real.pi)) ^ 2) / 2)

theorem escapingWindowRadius_nonneg (a : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) : 0 ≤ escapingWindowRadius a N n := by
  unfold escapingWindowRadius
  exact div_nonneg (mul_nonneg ha (escapingNoise_pos N hN).le) (integerBranchSlope_pos n).le

theorem escapingWindow_measurable (a : ℝ) (N n : ℕ) :
    MeasurableSet (escapingWindow a N n) := by
  unfold escapingWindow
  exact measurableSet_Icc

/-- Membership in a P1 window is exactly the expected absolute-displacement
constraint. -/
theorem sub_mem_escapingWindow_iff_abs_le (a : ℝ) (N n : ℕ) (x : ℝ) :
    x ∈ escapingWindow a N n ↔ |x - (n : ℝ)| ≤ escapingWindowRadius a N n := by
  unfold escapingWindow
  rw [Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

theorem escapingWindowDensityLower_nonneg (a : ℝ) (N n : ℕ) :
    0 ≤ escapingWindowDensityLower a N n := by
  unfold escapingWindowDensityLower
  apply mul_nonneg
  · exact mul_nonneg (escapingPrior_nonneg n) (Real.exp_nonneg _)
  · exact mul_nonneg (by positivity) (Real.exp_nonneg _)

/-- The normalized Gaussian-prior notation used by the true posterior agrees
with the coefficient notation used in the clean-fibre calculation. -/
theorem escapingPrior_nat_eq_standardGaussianDensity (n : ℕ) :
    escapingPrior n = standardGaussianDensity n := by
  unfold escapingPrior gaussianPDFReal standardGaussianDensity
  simp only [sub_zero, NNReal.coe_one]
  rw [show 2 * Real.pi * (1 : ℝ) = 2 * Real.pi by ring, Real.sqrt_inv]
  norm_num

/-- Noise scale cancels the Gaussian likelihood peak exactly. -/
theorem escapingNoise_mul_likelihood_peak (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    epsilon * (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hbase : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [show 2 * Real.pi * epsilon ^ 2 = (2 * Real.pi) * (epsilon ^ 2) by ring,
    Real.sqrt_mul hbase.le, Real.sqrt_sq hepsilon.le]
  field_simp

/-- The branch radius cancels the local derivative exactly against the Gaussian
prior at the integer fibre atom. -/
theorem standardGaussianDensity_mul_windowRadius (a : ℝ) (N n : ℕ) :
    standardGaussianDensity n * (a * escapingNoise N / integerBranchSlope n) =
      a * escapingNoise N * ((2 * Real.pi)⁻¹.sqrt / Real.pi) := by
  have hslope : integerBranchSlope n ≠ 0 := (integerBranchSlope_pos n).ne'
  calc
    standardGaussianDensity n * (a * escapingNoise N / integerBranchSlope n) =
        a * escapingNoise N * (standardGaussianDensity n / integerBranchSlope n) := by
      field_simp
    _ = a * escapingNoise N * ((2 * Real.pi)⁻¹.sqrt / Real.pi) := by
      rw [integer_branch_coefficient_constant]

/-- The local lower-mass expression is exactly independent of the branch
index after the two Gaussian cancellations.  Only the controlled finite-
`N` distortion factors remain. -/
theorem escapingWindowLower_times_length_eq (a : ℝ) (N n : ℕ) (hN : 0 < N) :
    escapingWindowDensityLower a N n * (2 * escapingWindowRadius a N n) =
      (2 * a) * ((2 * Real.pi)⁻¹.sqrt / Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(a / (Real.pi * (N : ℝ))) -
          (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2) *
        Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2) := by
  unfold escapingWindowDensityLower escapingWindowRadius
  rw [escapingPrior_nat_eq_standardGaussianDensity]
  calc
    (standardGaussianDensity n * Real.exp (-(a / (Real.pi * (N : ℝ))) -
      (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2)) *
        ((Real.sqrt (2 * Real.pi * escapingNoise N ^ 2))⁻¹ *
          Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2)) *
        (2 * (a * escapingNoise N / integerBranchSlope n)) =
      2 * (standardGaussianDensity n *
        (a * escapingNoise N / integerBranchSlope n)) *
        (Real.sqrt (2 * Real.pi * escapingNoise N ^ 2))⁻¹ *
        Real.exp (-(a / (Real.pi * (N : ℝ))) -
          (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2) *
        Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2) := by ring
    _ = 2 * (a * escapingNoise N * ((2 * Real.pi)⁻¹.sqrt / Real.pi)) *
        (Real.sqrt (2 * Real.pi * escapingNoise N ^ 2))⁻¹ *
        Real.exp (-(a / (Real.pi * (N : ℝ))) -
          (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2) *
        Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2) := by
      rw [standardGaussianDensity_mul_windowRadius]
    _ = (2 * a) * ((2 * Real.pi)⁻¹.sqrt / Real.pi) *
        (escapingNoise N * (Real.sqrt (2 * Real.pi * escapingNoise N ^ 2))⁻¹) *
        Real.exp (-(a / (Real.pi * (N : ℝ))) -
          (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2) *
        Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2) := by ring
    _ = (2 * a) * ((2 * Real.pi)⁻¹.sqrt / Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(a / (Real.pi * (N : ℝ))) -
          (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2) *
        Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2) := by
      rw [escapingNoise_mul_likelihood_peak (escapingNoise N) (escapingNoise_pos N hN)]

theorem scaled_window_first_distortion_le (a : ℝ) (N : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) :
    a / (Real.pi * (N : ℝ)) ≤ a / Real.pi := by
  have hNreal : 1 ≤ (N : ℝ) := by
    have hnat : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN)
    exact_mod_cast hnat
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_le_div_iff₀ (mul_pos hpi (by positivity)) hpi]
  have hprod : Real.pi ≤ Real.pi * (N : ℝ) :=
    le_mul_of_one_le_right hpi.le hNreal
  have hmul := mul_le_mul_of_nonneg_left hprod ha
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

theorem scaled_window_second_distortion_le (a : ℝ) (N : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) :
    a / (Real.pi * (N : ℝ) ^ 2) ≤ a / Real.pi := by
  have hNreal : 1 ≤ (N : ℝ) := by
    have hnat : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN)
    exact_mod_cast hnat
  have hN2 : 1 ≤ (N : ℝ) ^ 2 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_le_div_iff₀ (mul_pos hpi (by positivity)) hpi]
  have hprod : Real.pi ≤ Real.pi * (N : ℝ) ^ 2 :=
    le_mul_of_one_le_right hpi.le hN2
  have hmul := mul_le_mul_of_nonneg_left hprod ha
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

/-- Uniform lower bound for the two finite-window distortion factors. -/
theorem scaled_window_distortion_lower (a : ℝ) (N : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) :
    Real.exp (-(a / Real.pi) - (a / Real.pi) ^ 2 / 2) *
      Real.exp (-((a * Real.exp (a / Real.pi)) ^ 2) / 2) ≤
    Real.exp (-(a / (Real.pi * (N : ℝ))) -
      (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2) *
      Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2) := by
  have hfirst : a / (Real.pi * (N : ℝ)) ≤ a / Real.pi :=
    scaled_window_first_distortion_le a N ha hN
  have hsecond : a / (Real.pi * (N : ℝ) ^ 2) ≤ a / Real.pi :=
    scaled_window_second_distortion_le a N ha hN
  have hq : 0 ≤ a / Real.pi := by positivity
  have hsquares : (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 ≤ (a / Real.pi) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hq]
    have hnonneg : 0 ≤ a / (Real.pi * (N : ℝ) ^ 2) := by positivity
    simpa [abs_of_nonneg hnonneg] using hsecond
  have hAexpo : -(a / Real.pi) - (a / Real.pi) ^ 2 / 2 ≤
      -(a / (Real.pi * (N : ℝ))) -
        (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2 := by
    nlinarith
  have hA : Real.exp (-(a / Real.pi) - (a / Real.pi) ^ 2 / 2) ≤
      Real.exp (-(a / (Real.pi * (N : ℝ))) -
        (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2) :=
    Real.exp_le_exp_of_le hAexpo
  have hBarg : a * Real.exp (a / (Real.pi * (N : ℝ))) ≤
      a * Real.exp (a / Real.pi) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le hfirst) ha
  have hBnonneg : 0 ≤ a * Real.exp (a / Real.pi) := mul_nonneg ha (Real.exp_nonneg _)
  have hBsquares : (a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2 ≤
      (a * Real.exp (a / Real.pi)) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hBnonneg]
    have hBleft : 0 ≤ a * Real.exp (a / (Real.pi * (N : ℝ))) :=
      mul_nonneg ha (Real.exp_nonneg _)
    simpa [abs_of_nonneg hBleft] using hBarg
  have hBexpo : -((a * Real.exp (a / Real.pi)) ^ 2) / 2 ≤
      -((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2 := by
    nlinarith
  have hB : Real.exp (-((a * Real.exp (a / Real.pi)) ^ 2) / 2) ≤
      Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2) :=
    Real.exp_le_exp_of_le hBexpo
  exact mul_le_mul hA hB (Real.exp_nonneg _) (Real.exp_nonneg _)

/-- Every actual window has at least the uniform local mass floor.  This is
the branchwise statement that will be summed only after disjointness is
proved, rather than assuming a coefficient series at the outset. -/
theorem escapingUniformWindowMass_le_windowLower_times_length (a : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) :
    escapingUniformWindowMass a ≤
      escapingWindowDensityLower a N n * (2 * escapingWindowRadius a N n) := by
  rw [escapingWindowLower_times_length_eq a N n hN]
  unfold escapingUniformWindowMass
  have hfactor := scaled_window_distortion_lower a N ha hN
  have hbase : 0 ≤ (2 * a) * ((2 * Real.pi)⁻¹.sqrt / Real.pi) *
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    positivity
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hfactor hbase

theorem escapingUniformWindowMass_pos (a : ℝ) (ha : 0 < a) :
    0 < escapingUniformWindowMass a := by
  unfold escapingUniformWindowMass
  positivity

/-- At the fixed admissible window parameter `pi / 8`, every branch through
`N` has radius at most `1/8`; this supplies a concrete separation margin
without importing an assumed summable envelope. -/
theorem pi_div_eight_windowRadius_le_eighth (N n : ℕ)
    (hN : 0 < N) (hn : n ≤ N) :
    escapingWindowRadius (Real.pi / 8) N n ≤ 1 / 8 := by
  calc
    escapingWindowRadius (Real.pi / 8) N n ≤ 1 / (8 * (N : ℝ) ^ 2) := by
      unfold escapingWindowRadius
      rw [show Real.pi / 8 * escapingNoise N / integerBranchSlope n =
        (Real.pi / 8) * (escapingNoise N / integerBranchSlope n) by ring]
      calc
        (Real.pi / 8) * (escapingNoise N / integerBranchSlope n) ≤
            (Real.pi / 8) * (1 / (Real.pi * (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (escapingNoise_over_integerBranchSlope_le N n hN hn) (by positivity)
        _ = 1 / (8 * (N : ℝ) ^ 2) := by field_simp
    _ ≤ 1 / 8 := by
      have hNreal : 1 ≤ (N : ℝ) := by
        have hnat : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN)
        exact_mod_cast hnat
      have hN2 : 1 ≤ (N : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

/-- The first `N` moving windows at the fixed `pi / 8` parameter are pairwise
disjoint.  This is the exact geometric condition needed before their local
evidence lower bounds can legitimately be summed. -/
theorem pi_div_eight_windows_disjoint (N n m : ℕ)
    (hN : 0 < N) (hn : n ≤ N) (hm : m ≤ N) (hne : n ≠ m) :
    Disjoint (escapingWindow (Real.pi / 8) N n)
      (escapingWindow (Real.pi / 8) N m) := by
  rw [Set.disjoint_left]
  intro x hxn hxm
  have hrn : escapingWindowRadius (Real.pi / 8) N n ≤ 1 / 8 :=
    pi_div_eight_windowRadius_le_eighth N n hN hn
  have hrm : escapingWindowRadius (Real.pi / 8) N m ≤ 1 / 8 :=
    pi_div_eight_windowRadius_le_eighth N m hN hm
  unfold escapingWindow at hxn hxm
  rw [Set.mem_Icc] at hxn hxm
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · have hgapNat : n + 1 ≤ m := Nat.succ_le_iff.mpr hnm
    have hgap : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgapNat
    linarith
  · have hgapNat : m + 1 ≤ n := Nat.succ_le_iff.mpr hmn
    have hgap : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgapNat
    linarith

/-- Every point in the selected window satisfies the density lower bound for
the real Gaussian posterior model. -/
theorem escapingWindowDensityLower_pointwise (a : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) (hn : n ≤ N) (x : ℝ)
    (hx : x ∈ escapingWindow a N n) :
    escapingWindowDensityLower a N n ≤
      escapingUnnormalizedDensity (escapingNoise N) x := by
  have hdelta : |x - (n : ℝ)| ≤ a * escapingNoise N / integerBranchSlope n := by
    simpa [escapingWindowRadius] using
      (sub_mem_escapingWindow_iff_abs_le a N n x).mp hx
  have h := escapingUnnormalizedDensity_on_scaled_window_lower a N n ha hN hn
    (x - (n : ℝ)) hdelta
  have hidentity : (n : ℝ) + (x - (n : ℝ)) = x := by ring
  rw [hidentity] at h
  exact h

/-- The local evidence on every selected branch is bounded below by its
explicit density floor times the exact interval length.  This theorem uses
Lebesgue integration of the actual posterior density; it has not replaced
the interval by a discrete branch coefficient. -/
theorem escapingWindow_integral_lower (a : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) (hn : n ≤ N) :
    escapingWindowDensityLower a N n * (2 * escapingWindowRadius a N n) ≤
      ∫ x in escapingWindow a N n,
        escapingUnnormalizedDensity (escapingNoise N) x := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ escapingWindowDensityLower a N n)
      (escapingWindow a N n) := by
    apply integrableOn_const
    · exact (measure_Icc_lt_top).ne
    · exact enorm_ne_top
  have hdensity : IntegrableOn (escapingUnnormalizedDensity (escapingNoise N))
      (escapingWindow a N n) :=
    (escapingUnnormalizedDensity_integrable (escapingNoise_pos N hN)).integrableOn
  have hmono : (fun _ : ℝ ↦ escapingWindowDensityLower a N n) ≤ᵐ[
      volume.restrict (escapingWindow a N n)]
      escapingUnnormalizedDensity (escapingNoise N) := by
    filter_upwards [ae_restrict_mem (escapingWindow_measurable a N n)] with x hx
    exact escapingWindowDensityLower_pointwise a N n ha hN hn x hx
  have hint := setIntegral_mono_ae_restrict hconst hdensity hmono
  have hradius : 0 ≤ escapingWindowRadius a N n := escapingWindowRadius_nonneg a N n ha hN
  rw [setIntegral_const] at hint
  have hmeasure : volume.real (escapingWindow a N n) = 2 * escapingWindowRadius a N n := by
    unfold escapingWindow
    rw [MeasureTheory.measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal]
    · ring
    · linarith
  rw [hmeasure] at hint
  simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hint

/-- The actual P1 Gaussian evidence grows at least linearly along the declared
escaping-noise sequence.  The proof sums only explicitly disjoint Lebesgue
windows of the true posterior density; no divergent formal coefficient series
is substituted for evidence. -/
theorem escapingEvidence_linear_lower (N : ℕ) (hN : 0 < N) :
    (N : ℝ) * escapingUniformWindowMass (Real.pi / 8) ≤
      escapingEvidence (escapingNoise N) := by
  classical
  let t : Finset ℕ := Finset.Icc 1 N
  have hmeas : ∀ i ∈ t, MeasurableSet (escapingWindow (Real.pi / 8) N i) := by
    intro i hi
    exact escapingWindow_measurable _ _ _
  have hpair : Set.Pairwise (↑t)
      (Function.onFun Disjoint (escapingWindow (Real.pi / 8) N)) := by
    intro i hi j hj hij
    have hi' : 1 ≤ i ∧ i ≤ N := Finset.mem_Icc.mp hi
    have hj' : 1 ≤ j ∧ j ≤ N := Finset.mem_Icc.mp hj
    exact pi_div_eight_windows_disjoint N i j hN hi'.2 hj'.2 hij
  have hint : ∀ i ∈ t, IntegrableOn (escapingUnnormalizedDensity (escapingNoise N))
      (escapingWindow (Real.pi / 8) N i) := by
    intro i hi
    exact (escapingUnnormalizedDensity_integrable (escapingNoise_pos N hN)).integrableOn
  have hunion := integral_biUnion_finset t hmeas hpair hint
  have hsum : ∑ i ∈ t, escapingUniformWindowMass (Real.pi / 8) ≤
      ∑ i ∈ t, ∫ x in escapingWindow (Real.pi / 8) N i,
        escapingUnnormalizedDensity (escapingNoise N) x := by
    apply Finset.sum_le_sum
    intro i hi
    exact (escapingUniformWindowMass_le_windowLower_times_length (Real.pi / 8) N i
      (by positivity) hN).trans
      (escapingWindow_integral_lower (Real.pi / 8) N i (by positivity) hN
        (Finset.mem_Icc.mp hi).2)
  have hcard : t.card = N := by
    dsimp [t]
    rw [Nat.card_Icc]
    omega
  calc
    (N : ℝ) * escapingUniformWindowMass (Real.pi / 8) =
        ∑ i ∈ t, escapingUniformWindowMass (Real.pi / 8) := by
      rw [Finset.sum_const, hcard]
      simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ t, ∫ x in escapingWindow (Real.pi / 8) N i,
        escapingUnnormalizedDensity (escapingNoise N) x := hsum
    _ = ∫ x in ⋃ i ∈ t, escapingWindow (Real.pi / 8) N i,
        escapingUnnormalizedDensity (escapingNoise N) x := hunion.symm
    _ ≤ escapingEvidence (escapingNoise N) :=
      escapingSetMass_le_evidence (escapingNoise_pos N hN) _

end

end VPSP.P1EscapingPosteriorWindows

#print axioms VPSP.P1EscapingPosteriorWindows.escapingWindowDensityLower_pointwise
#print axioms VPSP.P1EscapingPosteriorWindows.escapingWindow_integral_lower
#print axioms VPSP.P1EscapingPosteriorWindows.escapingWindowLower_times_length_eq
#print axioms VPSP.P1EscapingPosteriorWindows.escapingUniformWindowMass_le_windowLower_times_length
#print axioms VPSP.P1EscapingPosteriorWindows.pi_div_eight_windows_disjoint
#print axioms VPSP.P1EscapingPosteriorWindows.escapingEvidence_linear_lower
