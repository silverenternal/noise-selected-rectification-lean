import Research.NoiseSelectedRectification.P1CompactGeometry
import Research.NoiseSelectedRectification.P1EscapingPosteriorWindows

/-!
# Escape of the actual P1 Gaussian posterior

This is the normalized conclusion of the P1 sharpness construction.  The
separate window module proves a lower bound for the true Lebesgue evidence;
the compact-geometry module proves a uniform numerator bound on every fixed
symmetric compact interval.  Here they are divided only after both signs and
normalizations have been proved, yielding escape of actual posterior mass
along the explicit positive-noise sequence.

The theorem is intentionally an escape/non-tightness result, not a claim that
a divergent formal local coefficient sum alone determines a posterior law.
-/

namespace VPSP.P1EscapingPosteriorNonTightness

open MeasureTheory ProbabilityTheory
open scoped NNReal
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P1EscapingPosteriorModel
open VPSP.P1EscapingPosteriorWindows
open VPSP.P1CompactGeometry

noncomputable section

/-- Exact compact posterior-mass upper bound along the declared escaping
noise schedule.  The numerator is controlled by the nonlinear compact-cell
geometry, while the denominator is the independent disjoint-window evidence
lower bound. -/
theorem compact_posterior_mass_upper (M N : ℕ) (hN : 0 < N) :
    escapingPosteriorMass (escapingNoise N) (Set.Icc (-(M : ℝ)) (M : ℝ)) ≤
      (((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) *
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          (2 * Real.exp (-((M : ℝ) ^ 2) / 2))⁻¹)) /
        ((N : ℝ) * escapingUniformWindowMass (Real.pi / 8)) := by
  let K : Set ℝ := Set.Icc (-(M : ℝ)) (M : ℝ)
  let B : ℝ := ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) *
    ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.exp (-((M : ℝ) ^ 2) / 2))⁻¹)
  let c : ℝ := escapingUniformWindowMass (Real.pi / 8)
  have hc : 0 < c := escapingUniformWindowMass_pos (Real.pi / 8) (by positivity)
  have hden : 0 < (N : ℝ) * c := mul_pos (by exact_mod_cast hN) hc
  have hZlower : (N : ℝ) * c ≤ escapingEvidence (escapingNoise N) :=
    escapingEvidence_linear_lower N hN
  have hZpos : 0 < escapingEvidence (escapingNoise N) :=
    escapingEvidence_pos (escapingNoise_pos N hN)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hnum : ∫ x in K, escapingUnnormalizedDensity (escapingNoise N) x ≤ B := by
    dsimp [K, B]
    exact compact_numerator_uniform_bound M (escapingNoise_pos N hN)
  have hinv : (escapingEvidence (escapingNoise N))⁻¹ ≤ ((N : ℝ) * c)⁻¹ :=
    (inv_le_inv₀ hZpos hden).mpr hZlower
  change (escapingEvidence (escapingNoise N))⁻¹ *
      ∫ x in K, escapingUnnormalizedDensity (escapingNoise N) x ≤ B / ((N : ℝ) * c)
  calc
    (escapingEvidence (escapingNoise N))⁻¹ *
        ∫ x in K, escapingUnnormalizedDensity (escapingNoise N) x ≤
        (escapingEvidence (escapingNoise N))⁻¹ * B :=
      mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZpos.le)
    _ ≤ ((N : ℝ) * c)⁻¹ * B := mul_le_mul_of_nonneg_right hinv hB
    _ = B / ((N : ℝ) * c) := by
      rw [div_eq_mul_inv]
      ring

/-- Every fixed symmetric compact interval receives arbitrarily small mass
along the explicit positive-noise sequence.  This is a quantitative escape
statement for the normalized posterior, with a threshold constructed from
the compact numerator constant and the certified window mass. -/
theorem compact_posterior_mass_eventually_lt (M : ℕ) {eta : ℝ}
    (heta : 0 < eta) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      escapingPosteriorMass (escapingNoise N) (Set.Icc (-(M : ℝ)) (M : ℝ)) < eta := by
  let B : ℝ := ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) *
    ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.exp (-((M : ℝ) ^ 2) / 2))⁻¹)
  let c : ℝ := escapingUniformWindowMass (Real.pi / 8)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hc : 0 < c := escapingUniformWindowMass_pos (Real.pi / 8) (by positivity)
  have hetac : 0 < eta * c := mul_pos heta hc
  obtain ⟨N0, hN0⟩ := exists_nat_gt (B / (eta * c))
  refine ⟨N0, ?_⟩
  intro N hN0N
  have hN0real : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0N
  have hfrac_lt_N : B / (eta * c) < (N : ℝ) := hN0.trans_le hN0real
  have hNposreal : 0 < (N : ℝ) := by
    have hquot_nonneg : 0 ≤ B / (eta * c) := div_nonneg hB hetac.le
    exact lt_of_le_of_lt hquot_nonneg hfrac_lt_N
  have hNpos : 0 < N := by exact_mod_cast hNposreal
  have hbound := compact_posterior_mass_upper M N hNpos
  have hkernel : B / ((N : ℝ) * c) < eta := by
    rw [div_lt_iff₀ (mul_pos hNposreal hc)]
    have hscaled : B < (N : ℝ) * (eta * c) :=
      (div_lt_iff₀ hetac).mp hfrac_lt_N
    calc
      B < (N : ℝ) * (eta * c) := hscaled
      _ = eta * ((N : ℝ) * c) := by ring
  exact hbound.trans_lt hkernel

/-- The preceding escape threshold can always be chosen positive.  Retaining
this fact prevents any later compact-exhaustion argument from accidentally
invoking a zero-noise likelihood at the initial index. -/
theorem compact_posterior_mass_eventually_lt_pos (M : ℕ) {eta : ℝ}
    (heta : 0 < eta) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      escapingPosteriorMass (escapingNoise N) (Set.Icc (-(M : ℝ)) (M : ℝ)) < eta := by
  let B : ℝ := ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) *
    ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.exp (-((M : ℝ) ^ 2) / 2))⁻¹)
  let c : ℝ := escapingUniformWindowMass (Real.pi / 8)
  have hcard : 0 < (Finset.Icc (-(M : ℤ)) (M : ℤ)).card := by
    apply Finset.card_pos.mpr
    refine ⟨0, Finset.mem_Icc.mpr ?_⟩
    constructor <;> simp
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hBpos : 0 < B := by
    dsimp [B]
    apply mul_pos
    · exact_mod_cast hcard
    · positivity
  have hc : 0 < c := escapingUniformWindowMass_pos (Real.pi / 8) (by positivity)
  have hetac : 0 < eta * c := mul_pos heta hc
  obtain ⟨N0, hN0⟩ := exists_nat_gt (B / (eta * c))
  have hquotpos : 0 < B / (eta * c) := div_pos hBpos hetac
  have hN0posreal : 0 < (N0 : ℝ) := lt_trans hquotpos hN0
  have hN0pos : 0 < N0 := by exact_mod_cast hN0posreal
  refine ⟨N0, hN0pos, ?_⟩
  intro N hN0N
  have hN0real : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0N
  have hfrac_lt_N : B / (eta * c) < (N : ℝ) := hN0.trans_le hN0real
  have hNposreal : 0 < (N : ℝ) := by
    have hquot_nonneg : 0 ≤ B / (eta * c) := div_nonneg hB hetac.le
    exact lt_of_le_of_lt hquot_nonneg hfrac_lt_N
  have hNpos : 0 < N := by exact_mod_cast hNposreal
  have hbound := compact_posterior_mass_upper M N hNpos
  have hkernel : B / ((N : ℝ) * c) < eta := by
    rw [div_lt_iff₀ (mul_pos hNposreal hc)]
    have hscaled : B < (N : ℝ) * (eta * c) :=
      (div_lt_iff₀ hetac).mp hfrac_lt_N
    calc
      B < (N : ℝ) * (eta * c) := hscaled
      _ = eta * ((N : ℝ) * c) := by ring
  exact hbound.trans_lt hkernel

/-- Every compact subset of the source line receives arbitrarily small mass
along the positive escaping-noise sequence.  On `ℝ`, compactness is used only
to obtain a finite symmetric interval cover; the mass comparison itself is
the normalized-posterior monotonicity theorem from the model module. -/
theorem compact_posterior_mass_eventually_lt_of_isCompact (K : Set ℝ)
    (hK : IsCompact K) {eta : ℝ} (heta : 0 < eta) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      escapingPosteriorMass (escapingNoise N) K < eta := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_nat_ge |R|
  have hsubset : K ⊆ Set.Icc (-(M : ℝ)) (M : ℝ) := by
    intro x hx
    have hball : dist x 0 ≤ R := Metric.mem_closedBall.mp (hKR hx)
    have habs : |x| ≤ (M : ℝ) := by
      rw [Real.dist_eq] at hball
      simp only [sub_zero] at hball
      exact hball.trans (le_trans (le_abs_self R) hM)
    exact (abs_le.mp habs)
  obtain ⟨N0, hN0pos, hN0⟩ := compact_posterior_mass_eventually_lt_pos M heta
  refine ⟨N0, ?_⟩
  intro N hN
  calc
    escapingPosteriorMass (escapingNoise N) K ≤
        escapingPosteriorMass (escapingNoise N) (Set.Icc (-(M : ℝ)) (M : ℝ)) :=
      escapingPosteriorMass_mono (escapingNoise_pos N (hN0pos.trans_le hN)) hsubset
    _ < eta := hN0 N hN

end

end VPSP.P1EscapingPosteriorNonTightness

#print axioms VPSP.P1EscapingPosteriorNonTightness.compact_posterior_mass_upper
#print axioms VPSP.P1EscapingPosteriorNonTightness.compact_posterior_mass_eventually_lt
#print axioms VPSP.P1EscapingPosteriorNonTightness.compact_posterior_mass_eventually_lt_pos
#print axioms VPSP.P1EscapingPosteriorNonTightness.compact_posterior_mass_eventually_lt_of_isCompact
