import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Arithmetic core of the P1 escaping-posterior counterexample

This module certifies only the exact smooth forward map, its clean integer
fibre atoms, and the divergence of their formal local Gaussian coefficients.
It does not yet certify the kernel lower bound or posterior non-tightness;
those analytic estimates remain the substantive O1 obligations described in
P1_ESCAPING_POSTERIOR_COUNTEREXAMPLE.md.

No theorem here turns a divergent coefficient series into a posterior
statement. That invalid implication is precisely what the counterexample is
being built to refute.
-/

namespace VPSP.P1EscapingPosteriorCounterexample

open Filter Topology

noncomputable section

/-- Smooth forward map with a noncompact countable clean zero fibre. -/
def escapingForward (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) * Real.sin (Real.pi * x)

/-- Standard Gaussian prior density, without its ambient Lebesgue measure. -/
def standardGaussianDensity (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹.sqrt * Real.exp (-(x ^ 2) / 2)

/-- Absolute derivative predicted at the integer branch n. -/
def integerBranchSlope (n : ℕ) : ℝ :=
  Real.pi * Real.exp (-((n : ℝ) ^ 2) / 2)

/-- The noise schedule used to expose the progressively remote integer
branches in the sharpness construction. -/
def escapingNoise (N : ℕ) : ℝ :=
  Real.exp (-((N : ℝ) ^ 2) / 2) / (N : ℝ) ^ 2

/-- The sharpness witness is globally smooth; no nonsmooth patching is hidden
at the remote branches. -/
theorem contDiff_escapingForward : ContDiff ℝ ⊤ escapingForward := by
  unfold escapingForward
  fun_prop

/-- Every nonnegative integer is an exact zero of the smooth forward map. -/
theorem escapingForward_nat_zero (n : ℕ) :
    escapingForward n = 0 := by
  rw [escapingForward, show Real.pi * (n : ℝ) = (n : ℝ) * Real.pi by ring,
    Real.sin_nat_mul_pi, mul_zero]

/-- The candidate fibre contains no hidden roots: it is exactly the integer
lattice.  This rules out an artificial residual component in the sharpness
construction. -/
theorem escapingForward_eq_zero_iff (x : ℝ) :
    escapingForward x = 0 ↔ ∃ n : ℤ, x = (n : ℝ) := by
  constructor
  · intro hx
    rw [escapingForward] at hx
    have hsin : Real.sin (Real.pi * x) = 0 :=
      (mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    refine ⟨n, ?_⟩
    apply (mul_left_cancel₀ Real.pi_ne_zero)
    calc
      Real.pi * x = (n : ℝ) * Real.pi := hn.symm
      _ = Real.pi * (n : ℝ) := mul_comm _ _
  · rintro ⟨n, rfl⟩
    rw [escapingForward, show Real.pi * (n : ℝ) = (n : ℝ) * Real.pi by ring,
      Real.sin_int_mul_pi, mul_zero]

/-- The scalar exponent has derivative -x. -/
private theorem hasDerivAt_negative_half_square (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(u ^ 2) / 2) (-x) x := by
  simpa [pow_two] using
    (((hasDerivAt_id x).mul (hasDerivAt_id x)).neg.div_const 2)

/-- Exact derivative formula for the escaping forward map. -/
theorem hasDerivAt_escapingForward (x : ℝ) :
    HasDerivAt escapingForward
      (Real.exp (-(x ^ 2) / 2) *
        (Real.pi * Real.cos (Real.pi * x) - x * Real.sin (Real.pi * x))) x := by
  change HasDerivAt
    ((fun u : ℝ ↦ Real.exp (-(u ^ 2) / 2)) *
      (fun u : ℝ ↦ Real.sin (Real.pi * u)))
    (Real.exp (-(x ^ 2) / 2) *
      (Real.pi * Real.cos (Real.pi * x) - x * Real.sin (Real.pi * x))) x
  have hExp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * (-x)) x :=
    (hasDerivAt_negative_half_square x).exp
  have hLinear : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi x := by
    change HasDerivAt ((fun _ : ℝ ↦ Real.pi) * id) Real.pi x
    simpa only [zero_mul, mul_one, zero_add] using
      (hasDerivAt_const x Real.pi).mul (hasDerivAt_id x)
  have hSin : HasDerivAt (fun u : ℝ ↦ Real.sin (Real.pi * u))
      (Real.cos (Real.pi * x) * Real.pi) x :=
    (Real.hasDerivAt_sin (Real.pi * x)).comp x hLinear
  have hDerivative :
      (Real.exp (-(x ^ 2) / 2) * (-x)) * Real.sin (Real.pi * x) +
          Real.exp (-(x ^ 2) / 2) * (Real.cos (Real.pi * x) * Real.pi) =
        Real.exp (-(x ^ 2) / 2) *
          (Real.pi * Real.cos (Real.pi * x) - x * Real.sin (Real.pi * x)) := by
    ring
  rw [← hDerivative]
  exact hExp.mul hSin

/-- Every integer fibre atom is a genuinely clean (regular) root, not merely
an algebraic zero. -/
theorem deriv_escapingForward_int_ne_zero (n : ℤ) :
    deriv escapingForward (n : ℝ) ≠ 0 := by
  rw [(hasDerivAt_escapingForward (n : ℝ)).deriv]
  rw [show Real.pi * (n : ℝ) = (n : ℝ) * Real.pi by ring,
    Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, sub_zero]
  exact mul_ne_zero (Real.exp_ne_zero _)
    (mul_ne_zero Real.pi_ne_zero
      (zpow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)))

/-- At the escaping schedule, every branch through index `N` has a normal
window no wider than `1 / (pi N^2)`.  This is the scale separation behind the
disjoint local-likelihood intervals in the analytic sharpness proof. -/
theorem escapingNoise_over_integerBranchSlope_le (N n : ℕ)
    (hN : 0 < N) (hn : n ≤ N) :
    escapingNoise N / integerBranchSlope n ≤
      1 / (Real.pi * (N : ℝ) ^ 2) := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNsq : 0 < (N : ℝ) ^ 2 := sq_pos_of_pos hNreal
  have hsq : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    exact_mod_cast hn
  have hExp : Real.exp (-((N : ℝ) ^ 2) / 2) ≤
      Real.exp (-((n : ℝ) ^ 2) / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  rw [escapingNoise, integerBranchSlope]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnExp : 0 < Real.exp (-((n : ℝ) ^ 2) / 2) := Real.exp_pos _
  field_simp
  simpa only [neg_div] using hExp

theorem integerBranchSlope_pos (n : ℕ) : 0 < integerBranchSlope n := by
  exact mul_pos Real.pi_pos (Real.exp_pos _)

theorem escapingNoise_pos (N : ℕ) (hN : 0 < N) : 0 < escapingNoise N := by
  unfold escapingNoise
  apply div_pos
  · exact Real.exp_pos _
  · have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
    exact sq_pos_of_pos hNreal

/-- The exact forward map has a globally valid local branch bound.  Crucially,
this is a statement about the declared smooth map itself, not a linearized
surrogate: the right side retains the displacement-dependent exponential that
must be controlled before a Gaussian kernel estimate can be used. -/
theorem abs_escapingForward_add_nat_le (n : ℕ) (delta : ℝ) :
    |escapingForward ((n : ℝ) + delta)| ≤
      Real.pi * Real.exp (-((n : ℝ) ^ 2) / 2) *
        Real.exp ((n : ℝ) * |delta|) * |delta| := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsquare : -(((n : ℝ) + delta) ^ 2) / 2 ≤
      -((n : ℝ) ^ 2) / 2 + (n : ℝ) * |delta| := by
    have habs : -|delta| ≤ delta := neg_abs_le delta
    have hdelta_sq : 0 ≤ delta ^ 2 := sq_nonneg delta
    nlinarith
  have hexp : Real.exp (-(((n : ℝ) + delta) ^ 2) / 2) ≤
      Real.exp (-((n : ℝ) ^ 2) / 2 + (n : ℝ) * |delta|) :=
    Real.exp_le_exp_of_le hsquare
  have hsin_eq : Real.sin (Real.pi * ((n : ℝ) + delta)) =
      (-1 : ℝ) ^ n * Real.sin (Real.pi * delta) := by
    rw [show Real.pi * ((n : ℝ) + delta) =
      Real.pi * delta + (n : ℝ) * Real.pi by ring]
    exact Real.sin_add_nat_mul_pi (Real.pi * delta) n
  rw [escapingForward, abs_mul, abs_of_pos (Real.exp_pos _), hsin_eq, abs_mul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hsin : |Real.sin (Real.pi * delta)| ≤ Real.pi * |delta| := by
    calc
      |Real.sin (Real.pi * delta)| ≤ |Real.pi * delta| := Real.abs_sin_le_abs
      _ = Real.pi * |delta| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have hexp_split : Real.exp (-((n : ℝ) ^ 2) / 2 + (n : ℝ) * |delta|) =
      Real.exp (-((n : ℝ) ^ 2) / 2) * Real.exp ((n : ℝ) * |delta|) := by
    exact Real.exp_add _ _
  rw [hexp_split] at hexp
  calc
    Real.exp (-(((n : ℝ) + delta) ^ 2) / 2) * |Real.sin (Real.pi * delta)| ≤
        (Real.exp (-((n : ℝ) ^ 2) / 2) * Real.exp ((n : ℝ) * |delta|)) *
          (Real.pi * |delta|) :=
      mul_le_mul hexp hsin (abs_nonneg _) (by positivity)
    _ = Real.pi * Real.exp (-((n : ℝ) ^ 2) / 2) *
        Real.exp ((n : ℝ) * |delta|) * |delta| := by ring

/-- A moving branch window has an explicit Euclidean radius, obtained from
the actual noise-to-slope comparison. -/
theorem scaled_window_abs_le (a : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) (hn : n ≤ N) (delta : ℝ)
    (hdelta : |delta| ≤ a * escapingNoise N / integerBranchSlope n) :
    |delta| ≤ a / (Real.pi * (N : ℝ) ^ 2) := by
  have hscale_aux : a * (escapingNoise N / integerBranchSlope n) ≤
      a * (1 / (Real.pi * (N : ℝ) ^ 2)) := by
    exact mul_le_mul_of_nonneg_left
      (escapingNoise_over_integerBranchSlope_le N n hN hn) ha
  have hdelta' : |delta| ≤ a * (escapingNoise N / integerBranchSlope n) := by
    convert hdelta using 1
    ring
  calc
    |delta| ≤ a * (1 / (Real.pi * (N : ℝ) ^ 2)) := hdelta'.trans hscale_aux
    _ = a / (Real.pi * (N : ℝ) ^ 2) := by ring

/-- The same window controls the exponential distortion from translating the
Gaussian prior along the first `N` clean branches. -/
theorem scaled_window_nat_displacement_le (a : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) (hn : n ≤ N) (delta : ℝ)
    (hdelta : |delta| ≤ a * escapingNoise N / integerBranchSlope n) :
    (n : ℝ) * |delta| ≤ a / (Real.pi * (N : ℝ)) := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNreal_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have habs : |delta| ≤ a / (Real.pi * (N : ℝ) ^ 2) :=
    scaled_window_abs_le a N n ha hN hn delta hdelta
  calc
    (n : ℝ) * |delta| ≤ (N : ℝ) * |delta| :=
      mul_le_mul_of_nonneg_right hNreal_le (abs_nonneg delta)
    _ ≤ (N : ℝ) * (a / (Real.pi * (N : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left habs hNreal.le
    _ = a / (Real.pi * (N : ℝ)) := by field_simp

/-- The prescribed moving window remains in a true likelihood tube of the
actual forward map.  It is derived from the exact smooth `escapingForward`,
the noise schedule, and the derivative scale; no local-coefficient series is
assumed.  The retained exponential factor is uniform in the branch index and
is the quantity later fed to the Gaussian-kernel lower bound. -/
theorem abs_escapingForward_add_nat_le_scaled_window (a : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) (hn : n ≤ N) (delta : ℝ)
    (hdelta : |delta| ≤ a * escapingNoise N / integerBranchSlope n) :
    |escapingForward ((n : ℝ) + delta)| ≤
      a * escapingNoise N * Real.exp (a / (Real.pi * (N : ℝ))) := by
  have hnoise : 0 < escapingNoise N := escapingNoise_pos N hN
  have hscale : (n : ℝ) * |delta| ≤ a / (Real.pi * (N : ℝ)) :=
    scaled_window_nat_displacement_le a N n ha hN hn delta hdelta
  have hexp : Real.exp ((n : ℝ) * |delta|) ≤
      Real.exp (a / (Real.pi * (N : ℝ))) := Real.exp_le_exp_of_le hscale
  have hslope : 0 < integerBranchSlope n := integerBranchSlope_pos n
  have hprod : integerBranchSlope n * |delta| ≤ a * escapingNoise N := by
    calc
      integerBranchSlope n * |delta| ≤
          integerBranchSlope n * (a * escapingNoise N / integerBranchSlope n) :=
        mul_le_mul_of_nonneg_left hdelta hslope.le
      _ = a * escapingNoise N := by field_simp
  have hbase := abs_escapingForward_add_nat_le n delta
  have hslope_def : Real.pi * Real.exp (-((n : ℝ) ^ 2) / 2) = integerBranchSlope n := rfl
  rw [hslope_def] at hbase
  calc
    |escapingForward ((n : ℝ) + delta)| ≤
      (integerBranchSlope n * |delta|) * Real.exp ((n : ℝ) * |delta|) := by
      convert hbase using 1
      ring
    _ ≤ (a * escapingNoise N) * Real.exp ((n : ℝ) * |delta|) :=
      mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
    _ ≤ (a * escapingNoise N) * Real.exp (a / (Real.pi * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg ha hnoise.le)

/-- The formal local Gaussian coefficient at every integer branch is identical. -/
theorem integer_branch_coefficient_constant (n : ℕ) :
    standardGaussianDensity n / integerBranchSlope n =
      (2 * Real.pi)⁻¹.sqrt / Real.pi := by
  rw [standardGaussianDensity, integerBranchSlope]
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have hexp : Real.exp (-((n : ℝ) ^ 2) / 2) ≠ 0 := Real.exp_ne_zero _
  field_simp

/-- The formal local coefficient series cannot be summable. This is an exact
geometric warning only; the later kernel estimates must still prove escaped
posterior mass. -/
theorem integer_branch_coefficients_not_summable :
    ¬ Summable (fun n : ℕ ↦
      standardGaussianDensity n / integerBranchSlope n) := by
  intro hsum
  have hconst : Tendsto
      (fun _n : ℕ ↦ (2 * Real.pi)⁻¹.sqrt / Real.pi)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [integer_branch_coefficient_constant] using hsum.tendsto_atTop_zero
  have hzero : (2 * Real.pi)⁻¹.sqrt / Real.pi = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  have hpos : 0 < (2 * Real.pi)⁻¹.sqrt / Real.pi := by
    rw [Real.sqrt_inv]
    exact div_pos (inv_pos.2 (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)))
      Real.pi_pos
  exact (ne_of_gt hpos) hzero

end

end VPSP.P1EscapingPosteriorCounterexample

#print axioms VPSP.P1EscapingPosteriorCounterexample.escapingForward_nat_zero
#print axioms VPSP.P1EscapingPosteriorCounterexample.contDiff_escapingForward
#print axioms VPSP.P1EscapingPosteriorCounterexample.escapingForward_eq_zero_iff
#print axioms VPSP.P1EscapingPosteriorCounterexample.hasDerivAt_escapingForward
#print axioms VPSP.P1EscapingPosteriorCounterexample.deriv_escapingForward_int_ne_zero
#print axioms VPSP.P1EscapingPosteriorCounterexample.escapingNoise_over_integerBranchSlope_le
#print axioms VPSP.P1EscapingPosteriorCounterexample.integerBranchSlope_pos
#print axioms VPSP.P1EscapingPosteriorCounterexample.escapingNoise_pos
#print axioms VPSP.P1EscapingPosteriorCounterexample.abs_escapingForward_add_nat_le
#print axioms VPSP.P1EscapingPosteriorCounterexample.scaled_window_abs_le
#print axioms VPSP.P1EscapingPosteriorCounterexample.scaled_window_nat_displacement_le
#print axioms VPSP.P1EscapingPosteriorCounterexample.abs_escapingForward_add_nat_le_scaled_window
#print axioms VPSP.P1EscapingPosteriorCounterexample.integer_branch_coefficient_constant
#print axioms VPSP.P1EscapingPosteriorCounterexample.integer_branch_coefficients_not_summable
