import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Research.NoiseSelectedRectification.P1MixedCodimensionPolynomialWitness

/-!
# A nonproper countably variable-codimension geometry witness

The polynomial mixed witness validates a single noncompact codimension-one
sheet plus one isolated codimension-two component.  This module makes both
phenomena occur in one smooth map:

`F(x,y) = (y * sin(pi*x), y*(y-1))`.

Its zero fibre is the noncompact sheet `y = 0` together with the countable
set of isolated points `(n,1)`, `n : Z`.  The results below certify the actual
zero fibre, derivatives, and exact local residual-energy formulae.  They are
geometry facts for a test case, not a countable nonlinear coarea theorem or a
posterior-law claim.
-/

namespace VPSP.P1PeriodicMixedCodimensionWitness

open Filter Topology

noncomputable section

/-- A smooth nonproper map with one noncompact rank-one sheet and countably
many rank-two isolated fibre points. -/
def periodicMixedForward (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * Real.sin (Real.pi * z.1), z.2 * (z.2 - 1))

/-- The noncompact codimension-one component. -/
def periodicSheetPoint (s : ℝ) : ℝ × ℝ := (s, 0)

/-- The countable family of codimension-two components. -/
def periodicIsolatedPoint (n : ℤ) : ℝ × ℝ := ((n : ℝ), 1)

theorem periodicIsolatedPoint_injective : Function.Injective periodicIsolatedPoint := by
  intro n m hnm
  have hfirst : (n : ℝ) = (m : ℝ) := by
    simpa [periodicIsolatedPoint] using congrArg Prod.fst hnm
  exact_mod_cast hfirst

theorem periodicMixedForward_sheetPoint (s : ℝ) :
    periodicMixedForward (periodicSheetPoint s) = (0, 0) := by
  simp [periodicMixedForward, periodicSheetPoint]

theorem periodicMixedForward_isolatedPoint (n : ℤ) :
    periodicMixedForward (periodicIsolatedPoint n) = (0, 0) := by
  have hsin : Real.sin (Real.pi * (n : ℝ)) = 0 := by
    rw [mul_comm]
    exact Real.sin_int_mul_pi n
  simp [periodicMixedForward, periodicIsolatedPoint, hsin]

/-- The zero fibre is exactly the advertised noncompact sheet together with
the countable isolated family.  In particular this is not a finite-branch
analogue disguised as a countable atlas. -/
theorem periodicMixedForward_eq_zero_iff (z : ℝ × ℝ) :
    periodicMixedForward z = (0, 0) ↔
      z.2 = 0 ∨ ∃ n : ℤ, z = periodicIsolatedPoint n := by
  constructor
  · intro hz
    have hfirst : z.2 * Real.sin (Real.pi * z.1) = 0 := by
      simpa [periodicMixedForward] using congrArg Prod.fst hz
    have hsecond : z.2 * (z.2 - 1) = 0 := by
      simpa [periodicMixedForward] using congrArg Prod.snd hz
    rcases mul_eq_zero.mp hsecond with hy | hy
    · exact Or.inl hy
    · right
      have hyone : z.2 = 1 := sub_eq_zero.mp hy
      have hsin : Real.sin (Real.pi * z.1) = 0 := by
        rcases mul_eq_zero.mp hfirst with hzero | hsin
        · linarith
        · exact hsin
      rcases Real.sin_eq_zero_iff.mp hsin with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      apply Prod.ext
      · dsimp [periodicIsolatedPoint]
        have hphase : Real.pi * z.1 = (n : ℝ) * Real.pi := hn.symm
        nlinarith [Real.pi_pos]
      · simpa [periodicIsolatedPoint] using hyone
  · rintro (hy | ⟨n, rfl⟩)
    · simp [periodicMixedForward, hy]
    · exact periodicMixedForward_isolatedPoint n

/-- The actual Fréchet derivative, with the periodic normal coefficient kept
visible rather than replaced by a generic regularity assumption. -/
def periodicMixedForwardDerivative (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![z.2 * Real.pi * Real.cos (Real.pi * z.1), Real.sin (Real.pi * z.1);
      0, 2 * z.2 - 1]).toContinuousLinearMap

theorem hasFDerivAt_periodicMixedForward (z : ℝ × ℝ) :
    HasFDerivAt periodicMixedForward (periodicMixedForwardDerivative z) z := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hphase : HasFDerivAt (fun w : ℝ × ℝ => Real.pi * w.1)
      (Real.pi • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa [smul_eq_mul] using hfst.const_mul Real.pi
  have hsin : HasFDerivAt (fun w : ℝ × ℝ => Real.sin (Real.pi * w.1))
      (Real.cos (Real.pi * z.1) • (Real.pi • ContinuousLinearMap.fst ℝ ℝ ℝ)) z := by
    simpa using hphase.sin
  have hfirst := hsnd.mul hsin
  have hsecond := hsnd.mul (hsnd.sub_const 1)
  unfold periodicMixedForward periodicMixedForwardDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfirst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp [smul_eq_mul] <;> ring

/-- On the noncompact sheet, the unique active normal coordinate is vertical.
The scalar normal Gram factor is `1 + sin(pi*s)^2`, uniformly bounded below
by one even though it is genuinely nonconstant. -/
theorem periodicMixedForwardDerivative_on_sheet (s : ℝ) (w : ℝ × ℝ) :
    periodicMixedForwardDerivative (periodicSheetPoint s) w =
      w.2 • (Real.sin (Real.pi * s), -1) := by
  unfold periodicMixedForwardDerivative periodicSheetPoint
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  apply Prod.ext
  · simp [smul_eq_mul]
    ring
  · simp [smul_eq_mul]

def periodicSheetNormalGram (s : ℝ) : ℝ := Real.sin (Real.pi * s) ^ 2 + 1

theorem periodicSheetNormalGram_ge_one (s : ℝ) : 1 ≤ periodicSheetNormalGram s := by
  dsimp [periodicSheetNormalGram]
  nlinarith [sq_nonneg (Real.sin (Real.pi * s))]

/-- Exact sheet normal form.  The second residual contains the quadratic
term, so its local energy comparison is not a merely linearized assertion. -/
theorem periodicMixedForward_sheet_normal_form (s h : ℝ) :
    periodicMixedForward (s, h) =
      h • (Real.sin (Real.pi * s), -1) + (0, h ^ 2) := by
  apply Prod.ext
  · simp [periodicMixedForward, smul_eq_mul]
  · simp [periodicMixedForward, smul_eq_mul]
    ring

/-- Explicit Euclidean square residual energy. -/
def periodicMixedEnergy (z : ℝ × ℝ) : ℝ :=
  (periodicMixedForward z).1 ^ 2 + (periodicMixedForward z).2 ^ 2

theorem periodicMixedEnergy_on_sheet (s h : ℝ) :
    periodicMixedEnergy (s, h) =
      h ^ 2 * (Real.sin (Real.pi * s) ^ 2 + (h - 1) ^ 2) := by
  simp only [periodicMixedEnergy, periodicMixedForward]
  ring

/-- A uniform local lower normal bound along the entire noncompact sheet. -/
theorem periodicSheet_energy_lower_bound {s h : ℝ} (hh : |h| ≤ 1 / 2) :
    h ^ 2 * (Real.sin (Real.pi * s) ^ 2 + 1 / 4) ≤ periodicMixedEnergy (s, h) := by
  rw [periodicMixedEnergy_on_sheet]
  have hsq : 1 / 4 ≤ (h - 1) ^ 2 := by
    have hinterval : -(1 / 2 : ℝ) ≤ h ∧ h ≤ 1 / 2 := abs_le.mp hh
    nlinarith [sq_nonneg (h + 1 / 2)]
  have hfactor : Real.sin (Real.pi * s) ^ 2 + 1 / 4 ≤
      Real.sin (Real.pi * s) ^ 2 + (h - 1) ^ 2 := by linarith
  exact mul_le_mul_of_nonneg_left hfactor (sq_nonneg h)

/-- A translation chart at the `n`-th isolated point. -/
def periodicIsolatedTubeCoordinate (n : ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((n : ℝ) + z.1, 1 + z.2)

theorem periodicMixedForward_isolated_normal_form (n : ℤ) (u v : ℝ) :
    periodicMixedForward (periodicIsolatedTubeCoordinate n (u, v)) =
      ((1 + v) * ((-1 : ℝ) ^ n) * Real.sin (Real.pi * u), v * (1 + v)) := by
  have hphase : Real.pi * ((n : ℝ) + u) = (n : ℝ) * Real.pi + Real.pi * u := by ring
  have hsin : Real.sin (Real.pi * ((n : ℝ) + u)) =
      ((-1 : ℝ) ^ n) * Real.sin (Real.pi * u) := by
    rw [hphase, Real.sin_add, Real.sin_int_mul_pi, zero_mul,
      Real.cos_int_mul_pi]
    simp
  apply Prod.ext
  · simp [periodicMixedForward, periodicIsolatedTubeCoordinate, hsin]
    ring
  · simp [periodicMixedForward, periodicIsolatedTubeCoordinate]
    ring

theorem periodicMixedEnergy_at_isolated (n : ℤ) (u v : ℝ) :
    periodicMixedEnergy (periodicIsolatedTubeCoordinate n (u, v)) =
      (1 + v) ^ 2 * (Real.sin (Real.pi * u) ^ 2 + v ^ 2) := by
  rw [periodicMixedEnergy, periodicMixedForward_isolated_normal_form]
  have hsign_sq : (((-1 : ℝ) ^ n) ^ 2) = 1 := by
    rw [pow_two, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have heven : n + n = 2 * n := by ring
    rw [heven, zpow_mul]
    norm_num
  ring_nf
  rw [hsign_sq]
  ring

/-- The elementary sine lower bound yields a uniform nondegenerate horizontal
normal scale on every isolated branch.  It is stated separately so that the
use of an actual trigonometric estimate, rather than a supplied local
regularity constant, is visible. -/
theorem periodic_isolated_sine_lower {u : ℝ} (hu : |u| ≤ 1 / 4) :
    2 * |u| ≤ |Real.sin (Real.pi * u)| := by
  have harg : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  calc
    2 * |u| = (2 / Real.pi) * (Real.pi * |u|) := by field_simp
    _ ≤ |Real.sin (Real.pi * u)| := h

theorem periodic_isolated_sine_square_lower {u : ℝ} (hu : |u| ≤ 1 / 4) :
    4 * u ^ 2 ≤ Real.sin (Real.pi * u) ^ 2 := by
  have h := periodic_isolated_sine_lower hu
  have hsq : (2 * |u|) ^ 2 ≤ |Real.sin (Real.pi * u)| ^ 2 :=
    (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr h
  calc
    4 * u ^ 2 = (2 * |u|) ^ 2 := by nlinarith [sq_abs u]
    _ ≤ |Real.sin (Real.pi * u)| ^ 2 := hsq
    _ = Real.sin (Real.pi * u) ^ 2 := sq_abs _

/-- A true two-normal local energy lower bound, uniform over the full
countable isolated family.  Together with the exact normal form this gives
the required codimension-two geometry without hiding a branch-dependent
singular-scale assumption. -/
theorem periodicIsolated_energy_lower_bound {n : ℤ} {u v : ℝ}
    (hu : |u| ≤ 1 / 4) (hv : |v| ≤ 1 / 2) :
    u ^ 2 + v ^ 2 / 4 ≤ periodicMixedEnergy (periodicIsolatedTubeCoordinate n (u, v)) := by
  rw [periodicMixedEnergy_at_isolated]
  have hscale : (1 / 4 : ℝ) ≤ (1 + v) ^ 2 := by
    have hinterval : -(1 / 2 : ℝ) ≤ v ∧ v ≤ 1 / 2 := abs_le.mp hv
    nlinarith [sq_nonneg (v - 1 / 2)]
  have hsine := periodic_isolated_sine_square_lower hu
  have hcore : 4 * u ^ 2 + v ^ 2 ≤ Real.sin (Real.pi * u) ^ 2 + v ^ 2 := by
    linarith
  have hnonneg : 0 ≤ Real.sin (Real.pi * u) ^ 2 + v ^ 2 := by positivity
  calc
    u ^ 2 + v ^ 2 / 4 = (1 / 4 : ℝ) * (4 * u ^ 2 + v ^ 2) := by ring
    _ ≤ (1 / 4 : ℝ) * (Real.sin (Real.pi * u) ^ 2 + v ^ 2) :=
      mul_le_mul_of_nonneg_left hcore (by norm_num)
    _ ≤ (1 + v) ^ 2 * (Real.sin (Real.pi * u) ^ 2 + v ^ 2) :=
      mul_le_mul_of_nonneg_right hscale hnonneg

/-- At every isolated point the derivative is a genuine invertible two-normal
map.  The determinant alternates in orientation but its absolute Gram scale
is constantly `pi`, hence is uniformly nondegenerate across the countable
family. -/
theorem periodicMixedForwardDerivative_at_isolatedPoint (n : ℤ) (w : ℝ × ℝ) :
    periodicMixedForwardDerivative (periodicIsolatedPoint n) w =
      (Real.pi * ((-1 : ℝ) ^ n) * w.1, w.2) := by
  have hsin : Real.sin (Real.pi * (n : ℝ)) = 0 := by
    rw [mul_comm]
    exact Real.sin_int_mul_pi n
  have hcos : Real.cos (Real.pi * (n : ℝ)) = (-1 : ℝ) ^ n := by
    rw [mul_comm]
    exact Real.cos_int_mul_pi n
  unfold periodicMixedForwardDerivative periodicIsolatedPoint
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  apply Prod.ext
  · simp [hsin, hcos]
  · simp [hsin, hcos]
    ring

theorem periodicMixedForwardDerivative_det_at_isolatedPoint (n : ℤ) :
    (periodicMixedForwardDerivative (periodicIsolatedPoint n)).det =
      Real.pi * ((-1 : ℝ) ^ n) := by
  have hsin : Real.sin (Real.pi * (n : ℝ)) = 0 := by
    rw [mul_comm]
    exact Real.sin_int_mul_pi n
  have hcos : Real.cos (Real.pi * (n : ℝ)) = (-1 : ℝ) ^ n := by
    rw [mul_comm]
    exact Real.cos_int_mul_pi n
  unfold periodicMixedForwardDerivative periodicIsolatedPoint
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  simp [hsin, hcos]
  ring

theorem periodicMixedForwardDerivative_det_at_isolatedPoint_ne_zero (n : ℤ) :
    (periodicMixedForwardDerivative (periodicIsolatedPoint n)).det ≠ 0 := by
  rw [periodicMixedForwardDerivative_det_at_isolatedPoint]
  exact mul_ne_zero Real.pi_ne_zero (zpow_ne_zero _ (by norm_num))

/-- The isolated derivative has a uniform, coordinate-independent volume
scale: orientation alternates with the integer root, while the absolute
Jacobian is always `pi`.  This is the raw full-rank geometry later consumed
by the NSR-S live-Cramer bound; it is deliberately stated before any choice
of Borel pivot frame. -/
theorem abs_periodicMixedForwardDerivative_det_at_isolatedPoint (n : ℤ) :
    |(periodicMixedForwardDerivative (periodicIsolatedPoint n)).det| = Real.pi := by
  rw [periodicMixedForwardDerivative_det_at_isolatedPoint, abs_mul]
  have hsign : |(-1 : ℝ) ^ n| = 1 := by
    rw [abs_zpow]
    norm_num
  rw [hsign, mul_one, abs_of_pos Real.pi_pos]

/-- Before choosing any normal frame, the full-rank isolated derivative has
a uniform lower metric bound in the native product coordinates.  The first
component gains a factor `pi` and the second is unchanged, so alternating
orientation cannot degrade the lower scale.  A later NSR-S transport must
still account explicitly for the Euclidean/product norm comparison. -/
theorem norm_le_periodicMixedForwardDerivative_at_isolatedPoint
    (n : ℤ) (w : ℝ × ℝ) :
    ‖w‖ ≤ ‖periodicMixedForwardDerivative (periodicIsolatedPoint n) w‖ := by
  rw [periodicMixedForwardDerivative_at_isolatedPoint]
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le
  · calc
      ‖w.1‖ = 1 * ‖w.1‖ := by ring
      _ ≤ Real.pi * ‖w.1‖ := by
        gcongr
        linarith [Real.pi_gt_three]
      _ = ‖Real.pi * ((-1 : ℝ) ^ n) * w.1‖ := by
        rw [norm_mul, norm_mul]
        simp [Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ max ‖(Real.pi * ((-1 : ℝ) ^ n) * w.1, w.2).1‖
          ‖(Real.pi * ((-1 : ℝ) ^ n) * w.1, w.2).2‖ := le_max_left _ _
  · exact le_max_right _ _

end

#print axioms VPSP.P1PeriodicMixedCodimensionWitness.periodicMixedForward_eq_zero_iff
#print axioms VPSP.P1PeriodicMixedCodimensionWitness.hasFDerivAt_periodicMixedForward
#print axioms VPSP.P1PeriodicMixedCodimensionWitness.periodicMixedEnergy_at_isolated
#print axioms VPSP.P1PeriodicMixedCodimensionWitness.periodicMixedForwardDerivative_det_at_isolatedPoint_ne_zero
#print axioms VPSP.P1PeriodicMixedCodimensionWitness.abs_periodicMixedForwardDerivative_det_at_isolatedPoint
#print axioms VPSP.P1PeriodicMixedCodimensionWitness.norm_le_periodicMixedForwardDerivative_at_isolatedPoint
