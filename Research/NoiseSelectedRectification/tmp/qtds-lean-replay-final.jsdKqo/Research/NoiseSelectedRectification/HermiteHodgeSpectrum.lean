import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Candidate Hermite-Hodge viscosity spectrum

The analytic linearization predicts that a Gaussian-divergence-free vector
field in homogeneous Hermite chaos `n` is damped in slow OU-variance time at
rate `(n+1)/6`.  This file certifies the exact scalar calculation obtained by
differentiating the candidate multiplier under its time integral.

It does not identify this scalar with the Fréchet derivative of the full
rectification operator.  Conditional-density differentiation, the vector
Gaussian integration-by-parts identity, and the endpoint-ODE remainder remain
named analytic boundaries in `HERMITE_HODGE_SPECTRUM.md`.
-/

namespace VPSP.HermiteHodgeSpectrum

open scoped Interval
open Filter

/-- Pointwise logarithmic derivative at zero OU variance of the candidate
degree-`n` endpoint multiplier. -/
noncomputable def infinitesimalIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) - ((n - 1 : ℕ) : ℝ) * (1 - t) / 2 +
    ((n + 1 : ℕ) : ℝ) * (1 - t) * t / 2

/-- Positive slow-time damping rate predicted for Hermite degree `n`. -/
noncomputable def spectralRate (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) / 6

/-- The classical Shigekawa Weitzenbock identity gives Hodge-Kodaira
eigenvalue `n+1` on degree-`n` Gaussian chaos of one-forms. -/
noncomputable def hodgeKodairaEigenvalue (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ)

theorem spectralRate_eq_hodgeKodairaEigenvalue_div_six (n : ℕ) :
    spectralRate n = hodgeKodairaEigenvalue n / 6 := rfl

noncomputable def infinitesimalPrimitive (n : ℕ) (t : ℝ) : ℝ :=
  -(n : ℝ) * t / 2 + (n : ℝ) * t ^ 2 / 2 -
    ((n + 1 : ℕ) : ℝ) * t ^ 3 / 6

theorem hasDerivAt_infinitesimalPrimitive (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (infinitesimalPrimitive n) (infinitesimalIntegrand n t) t := by
  have hfirst : HasDerivAt (fun x : ℝ => -(n : ℝ) * x / 2) (-(n : ℝ) / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(n : ℝ))).div_const 2
  have hsecond : HasDerivAt (fun x : ℝ => (n : ℝ) * x ^ 2 / 2) ((n : ℝ) * t) t := by
    apply (((hasDerivAt_pow 2 t).const_mul (n : ℝ)).div_const 2).congr_deriv
    norm_num
    ring
  have hthird : HasDerivAt (fun x : ℝ => ((n + 1 : ℕ) : ℝ) * x ^ 3 / 6)
      (((n + 1 : ℕ) : ℝ) * t ^ 2 / 2) t := by
    apply (((hasDerivAt_pow 3 t).const_mul (((n + 1 : ℕ) : ℝ))).div_const 6).congr_deriv
    norm_num
    ring
  have hderiv := (hfirst.add hsecond).sub hthird
  unfold infinitesimalPrimitive
  apply hderiv.congr_deriv
  unfold infinitesimalIntegrand
  push_cast [Nat.cast_sub hn]
  ring

theorem integral_infinitesimalIntegrand (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, infinitesimalIntegrand n t) = -spectralRate n := by
  have hcont : Continuous (infinitesimalIntegrand n) := by
    unfold infinitesimalIntegrand
    fun_prop
  calc
    (∫ t in (0 : ℝ)..1, infinitesimalIntegrand n t) =
        infinitesimalPrimitive n 1 - infinitesimalPrimitive n 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_infinitesimalPrimitive n hn t)
        (hcont.intervalIntegrable 0 1)
    _ = -spectralRate n := by
      simp [infinitesimalPrimitive, spectralRate]
      ring

theorem spectralRate_pos (n : ℕ) :
    0 < spectralRate n := by
  rw [spectralRate]
  positivity

theorem spectralRate_succ (n : ℕ) :
    spectralRate (n + 1) = spectralRate n + 1 / 6 := by
  rw [spectralRate, spectralRate]
  push_cast
  ring

theorem spectralRate_strictMono : StrictMono spectralRate := by
  intro n m hnm
  rw [spectralRate, spectralRate]
  have hsucc : n + 1 < m + 1 := Nat.add_lt_add_right hnm 1
  exact div_lt_div_of_pos_right (by exact_mod_cast hsucc) (by norm_num)

@[simp] theorem spectralRate_one : spectralRate 1 = 1 / 3 := by
  norm_num [spectralRate]

@[simp] theorem spectralRate_three : spectralRate 3 = 2 / 3 := by
  norm_num [spectralRate]

/-- Candidate continuous slow-time amplitude of degree-`n` coexact error. -/
noncomputable def modeAmplitude (n : ℕ) (τ : ℝ) : ℝ :=
  Real.exp (-spectralRate n * τ)

theorem modeAmplitude_pos (n : ℕ) (τ : ℝ) :
    0 < modeAmplitude n τ := by
  exact Real.exp_pos _

@[simp] theorem modeAmplitude_zero (n : ℕ) :
    modeAmplitude n 0 = 1 := by
  simp [modeAmplitude]

theorem modeAmplitude_strictly_orders_degrees {n m : ℕ} {τ : ℝ}
    (hnm : n < m) (hτ : 0 < τ) :
    modeAmplitude m τ < modeAmplitude n τ := by
  rw [modeAmplitude, modeAmplitude, Real.exp_lt_exp]
  have hrate := spectralRate_strictMono hnm
  nlinarith

theorem modeAmplitude_tendsto_zero (n : ℕ) :
    Filter.Tendsto (modeAmplitude n) Filter.atTop (nhds 0) := by
  apply Real.tendsto_exp_atBot.comp
  exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (spectralRate_pos n))

theorem modeAmplitude_tendsto_zero_of_accumulated_time
    {ι : Type*} {l : Filter ι} {τ : ι → ℝ} (n : ℕ)
    (hτ : Filter.Tendsto τ l Filter.atTop) :
    Filter.Tendsto (fun i => modeAmplitude n (τ i)) l (nhds 0) :=
  (modeAmplitude_tendsto_zero n).comp hτ

end VPSP.HermiteHodgeSpectrum

#print axioms VPSP.HermiteHodgeSpectrum.integral_infinitesimalIntegrand
#print axioms VPSP.HermiteHodgeSpectrum.spectralRate_eq_hodgeKodairaEigenvalue_div_six
#print axioms VPSP.HermiteHodgeSpectrum.spectralRate_strictMono
#print axioms VPSP.HermiteHodgeSpectrum.spectralRate_one
#print axioms VPSP.HermiteHodgeSpectrum.spectralRate_three
#print axioms VPSP.HermiteHodgeSpectrum.modeAmplitude_strictly_orders_degrees
#print axioms VPSP.HermiteHodgeSpectrum.modeAmplitude_tendsto_zero_of_accumulated_time
