import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

namespace VPSP.P2SublevelEvidencePowerLaw

open MeasureTheory Set Filter

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
  (rho : Ω → ℝ)

def sublevelMass (t : ℝ) : ℝ := mu.real {x | rho x ≤ t}

def gaussianLikelihood (epsilon : ℝ) (x : Ω) : ℝ :=
  Real.exp (-(rho x) ^ 2 / (2 * epsilon ^ 2))

def gaussianEvidence (epsilon : ℝ) : ℝ := ∫ x, gaussianLikelihood rho epsilon x ∂mu

omit [MeasurableSpace Ω] in
theorem gaussianLikelihood_nonneg_le_one (epsilon : ℝ) (x : Ω) :
    0 ≤ gaussianLikelihood rho epsilon x ∧ gaussianLikelihood rho epsilon x ≤ 1 := by
  refine ⟨Real.exp_nonneg _, ?_⟩
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem integrable_gaussianLikelihood (hrho : Measurable rho) (epsilon : ℝ) :
    Integrable (gaussianLikelihood rho epsilon) mu := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (((hrho.pow_const 2).neg.div_const _).exp).aestronglyMeasurable
  · exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianLikelihood_nonneg_le_one rho epsilon x).1]
      exact (gaussianLikelihood_nonneg_le_one rho epsilon x).2)

theorem sublevelMass_mul_gaussian_le_evidence (hrho : Measurable rho)
    (hnonneg : ∀ x, 0 ≤ rho x) {epsilon t : ℝ} (hepsilon : 0 < epsilon) (ht : 0 ≤ t) :
    sublevelMass mu rho t * Real.exp (-t ^ 2 / (2 * epsilon ^ 2)) ≤
      gaussianEvidence mu rho epsilon := by
  let S := {x | rho x ≤ t}
  have hS : MeasurableSet S := measurableSet_le hrho measurable_const
  have hint := integrable_gaussianLikelihood mu rho hrho epsilon
  have hlow : (∫ x in S, Real.exp (-t ^ 2 / (2 * epsilon ^ 2)) ∂mu) ≤
      ∫ x in S, gaussianLikelihood rho epsilon x ∂mu := by
    apply setIntegral_mono_on (integrable_const _) hint.integrableOn hS
    intro x hx
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact neg_le_neg ((sq_le_sq₀ (hnonneg x) ht).mpr hx)
  have hwhole : (∫ x in S, gaussianLikelihood rho epsilon x ∂mu) ≤
      gaussianEvidence mu rho epsilon :=
    setIntegral_le_integral hint (ae_of_all _ (fun x => (gaussianLikelihood_nonneg_le_one rho epsilon x).1))
  simpa only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, sublevelMass,
    Measure.real, S] using hlow.trans hwhole

theorem sublevelMass_le_exp_half_mul_evidence (hrho : Measurable rho)
    (hnonneg : ∀ x, 0 ≤ rho x) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    sublevelMass mu rho epsilon ≤ Real.exp (1 / 2) * gaussianEvidence mu rho epsilon := by
  have h := sublevelMass_mul_gaussian_le_evidence mu rho hrho hnonneg hepsilon hepsilon.le
  have heq : -epsilon ^ 2 / (2 * epsilon ^ 2) = -(1 / 2 : ℝ) := by
    field_simp [hepsilon.ne']
  rw [heq] at h
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (1 / 2))
  have hexp : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    sublevelMass mu rho epsilon =
        Real.exp (1 / 2) * (sublevelMass mu rho epsilon * Real.exp (-(1 / 2 : ℝ))) := by
          rw [mul_left_comm, hexp, mul_one]
    _ ≤ _ := hh

theorem evidence_le_sublevelMass_add_exterior (hrho : Measurable rho)
    (hnonneg : ∀ x, 0 ≤ rho x) {epsilon t : ℝ} (hepsilon : 0 < epsilon) (ht : 0 ≤ t) :
    gaussianEvidence mu rho epsilon ≤ sublevelMass mu rho t +
      Real.exp (-t ^ 2 / (2 * epsilon ^ 2)) := by
  let S := {x | rho x ≤ t}
  have hS : MeasurableSet S := measurableSet_le hrho measurable_const
  let c := Real.exp (-t ^ 2 / (2 * epsilon ^ 2))
  have hpoint : ∀ x, gaussianLikelihood rho epsilon x ≤ S.indicator (fun _ => (1 : ℝ)) x + c := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact (gaussianLikelihood_nonneg_le_one rho epsilon x).2.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    · rw [indicator_of_notMem hx, zero_add]
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      have htx : t ≤ rho x := le_of_lt (lt_of_not_ge hx)
      exact neg_le_neg ((sq_le_sq₀ ht (hnonneg x)).mpr htx)
  have hh := integral_mono (integrable_gaussianLikelihood mu rho hrho epsilon)
    (((integrable_const (1 : ℝ)).indicator hS).add (integrable_const c)) hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add ((integrable_const (μ := mu) (1 : ℝ)).indicator hS) (integrable_const (μ := mu) c)] at hh
  simpa only [gaussianEvidence, integral_indicator hS, integral_const,
    Measure.restrict_apply_univ, smul_eq_mul, mul_one, measure_univ,
    ENNReal.toReal_one, one_mul, sublevelMass, Measure.real, S, c] using hh

theorem evidence_le_of_local_sublevel_power (hrho : Measurable rho)
    (hnonneg : ∀ x, 0 ≤ rho x) {epsilon delta C t : ℝ} {q : ℕ}
    (hepsilon : 0 < epsilon) (ht : 0 < t) (htdelta : t ≤ delta)
    (hvolume : ∀ s : ℝ, 0 < s → s ≤ delta → sublevelMass mu rho s ≤ C * s ^ q) :
    gaussianEvidence mu rho epsilon ≤ C * t ^ q +
      Real.exp (-t ^ 2 / (2 * epsilon ^ 2)) :=
  (evidence_le_sublevelMass_add_exterior mu rho hrho hnonneg hepsilon ht.le).trans
    (add_le_add (hvolume t ht htdelta) le_rfl)


omit rho in
theorem integrable_tsum_indicators (S : ℕ → Set Ω) (hS : ∀ n, MeasurableSet (S n))
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hsum : Summable w) :
    Integrable (fun x => ∑' n, (S n).indicator (fun _ => w n) x) mu ∧
    (∫ x, ∑' n, (S n).indicator (fun _ => w n) x ∂mu) =
      ∑' n, mu.real (S n) * w n := by
  let f := fun n x => (S n).indicator (fun _ => w n) x
  have hfmeas : ∀ n, Measurable (f n) := fun n => measurable_const.indicator (hS n)
  have hfnonneg : ∀ n x, 0 ≤ f n x := fun n x => indicator_nonneg (fun _ _ => hw n) x
  have hfle : ∀ n x, f n x ≤ w n := by
    intro n x
    by_cases hx : x ∈ S n
    · simp only [f, indicator_of_mem hx, le_refl]
    · simpa only [f, indicator_of_notMem hx] using hw n
  have hfsum : ∀ x, Summable (fun n => f n x) := fun x =>
    hsum.of_nonneg_of_le (fun n => hfnonneg n x) (fun n => hfle n x)
  have hint : Integrable (fun x => ∑' n, f n x) mu := by
    apply (integrable_const (∑' n, w n)).mono' (Measurable.tsum hfmeas).aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun n => hfnonneg n x))]
    exact (hfsum x).tsum_le_tsum (fun n => hfle n x) hsum
  refine ⟨hint, ?_⟩
  have hs := hasSum_integral_of_dominated_convergence (μ := mu)
    (fun n (_ : Ω) => w n) (fun n => (hfmeas n).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfnonneg n x)]
      exact hfle n x))
    (ae_of_all _ (fun _ => hsum)) (integrable_const _) (ae_of_all _ (fun x => (hfsum x).hasSum))
  have heq : (∫ x, ∑' n, f n x ∂mu) = ∑' n, ∫ x, f n x ∂mu := hs.tsum_eq.symm
  rw [heq]
  apply tsum_congr
  intro n
  simp only [f, integral_indicator (hS n), integral_const, Measure.restrict_apply_univ,
    Measure.real, smul_eq_mul]

def shellWeight (n : ℕ) : ℝ := Real.exp (-1) ^ (n + 1)

def powerShellConstant (q : ℕ) : ℝ :=
  Real.exp (3 / 2) * ∑' n : ℕ, ((n : ℝ) + 1) ^ q * shellWeight n

omit mu rho in
theorem summable_shellWeight : Summable shellWeight := by
  apply (summable_nat_add_iff 1).mpr
  apply summable_geometric_of_norm_lt_one
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

omit mu rho in
theorem summable_power_shellWeight (q : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ q * shellWeight n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one q
    (show ‖Real.exp (-1)‖ < 1 by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (by norm_num))
  simpa only [Nat.cast_add, Nat.cast_one, shellWeight] using (summable_nat_add_iff 1).mpr h



omit mu rho in
theorem powerShellConstant_pos (q : ℕ) : 0 < powerShellConstant q := by
  apply mul_pos (Real.exp_pos _)
  have h := (summable_power_shellWeight q).le_tsum 0
    (fun n _ => mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (Real.exp_nonneg _) _))
  have hfirst : 0 < ((0 : ℝ) + 1) ^ q * shellWeight 0 := by
    simp only [zero_add, one_pow, one_mul, shellWeight, zero_add, pow_one]
    exact Real.exp_pos _
  exact hfirst.trans_le (by simpa only [Nat.cast_zero] using h)

/-- A local sublevel-volume power bound controls the true Gaussian evidence
with an explicit derived shell constant and an exponential exterior term. -/
theorem evidence_le_power_add_exponential (hrho : Measurable rho)
    (hnonneg : ∀ x, 0 ≤ rho x) {delta C : ℝ} (hdelta : 0 < delta)
    (q : ℕ)
    (hvolume : ∀ t : ℝ, 0 < t → t ≤ delta → sublevelMass mu rho t ≤ C * t ^ q)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    gaussianEvidence mu rho epsilon ≤ powerShellConstant q * C * epsilon ^ q +
      Real.exp (-delta ^ 2 / (2 * epsilon ^ 2)) := by
  have hC : 0 ≤ C := by
    have hprod : 0 ≤ C * delta ^ q :=
      ENNReal.toReal_nonneg.trans (hvolume delta hdelta le_rfl)
    by_contra hneg
    exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (pow_pos hdelta q))
  let S : ℕ → Set Ω := fun n => {x | rho x ≤ min (((n : ℝ) + 1) * epsilon) delta}
  have hS : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le hrho measurable_const
  have hw : ∀ n, 0 ≤ shellWeight n := fun n => pow_nonneg (Real.exp_nonneg _) _
  let f := fun n x => (S n).indicator (fun _ => shellWeight n) x
  have hfnonneg : ∀ n x, 0 ≤ f n x := fun n x => indicator_nonneg (fun _ _ => hw n) x
  have hfle : ∀ n x, f n x ≤ shellWeight n := by
    intro n x
    by_cases hx : x ∈ S n
    · simp only [f, indicator_of_mem hx, le_refl]
    · simpa only [f, indicator_of_notMem hx] using hw n
  have hfsum : ∀ x, Summable (fun n => f n x) := fun x =>
    summable_shellWeight.of_nonneg_of_le (fun n => hfnonneg n x) (fun n => hfle n x)
  obtain ⟨hint, hintegral⟩ := integrable_tsum_indicators mu S hS shellWeight hw summable_shellWeight
  let c := Real.exp (-delta ^ 2 / (2 * epsilon ^ 2))
  have hpoint : ∀ x, gaussianLikelihood rho epsilon x ≤
      Real.exp (3 / 2) * (∑' n, f n x) + c := by
    intro x
    by_cases hx : rho x ≤ delta
    · let n := ⌊rho x / epsilon⌋₊
      have hn : (n : ℝ) ≤ rho x / epsilon := Nat.floor_le (div_nonneg (hnonneg x) hepsilon.le)
      have hnext : rho x ≤ ((n : ℝ) + 1) * epsilon :=
        (div_le_iff₀ hepsilon).mp (Nat.lt_floor_add_one (rho x / epsilon)).le
      have hmem : x ∈ S n := le_min hnext hx
      have hsle : shellWeight n ≤ ∑' j, f j x := by
        simpa only [f, indicator_of_mem hmem] using
          (hfsum x).le_tsum n (fun j _ => hfnonneg j x)
      have hgauss : gaussianLikelihood rho epsilon x ≤ Real.exp (3 / 2) * shellWeight n := by
        rw [gaussianLikelihood, shellWeight, ← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have heq : -(rho x) ^ 2 / (2 * epsilon ^ 2) = -(rho x / epsilon) ^ 2 / 2 := by
          field_simp
        rw [heq]
        push_cast
        nlinarith [sq_nonneg (rho x / epsilon - 1)]
      exact (hgauss.trans (mul_le_mul_of_nonneg_left hsle (Real.exp_nonneg _))).trans
        (le_add_of_nonneg_right (Real.exp_nonneg _))
    · have hgauss : gaussianLikelihood rho epsilon x ≤ c := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact neg_le_neg ((sq_le_sq₀ hdelta.le (hnonneg x)).mpr (le_of_lt (lt_of_not_ge hx)))
      exact hgauss.trans (le_add_of_nonneg_left
        (mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (fun n => hfnonneg n x))))
  have hmass : ∀ n, mu.real (S n) ≤ C * (((n : ℝ) + 1) * epsilon) ^ q := by
    intro n
    have ht : 0 < ((n : ℝ) + 1) * epsilon := mul_pos (by positivity) hepsilon
    have hh := hvolume (min (((n : ℝ) + 1) * epsilon) delta) (lt_min ht hdelta) (min_le_right _ _)
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_of_lt (lt_min ht hdelta)) (min_le_left _ _) q) hC)
  have hsumMass : Summable (fun n => mu.real (S n) * shellWeight n) := by
    apply summable_shellWeight.of_nonneg_of_le
    · intro n
      exact mul_nonneg ENNReal.toReal_nonneg (hw n)
    · intro n
      have hm : mu.real (S n) ≤ 1 := by
        simpa only [Measure.real, measure_univ, ENNReal.toReal_one] using
          ENNReal.toReal_mono (measure_ne_top mu univ) (measure_mono (subset_univ (S n)))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (hw n)
  have hseries : (∑' n, mu.real (S n) * shellWeight n) ≤
      (C * epsilon ^ q) * ∑' n : ℕ, ((n : ℝ) + 1) ^ q * shellWeight n := by
    rw [← tsum_mul_left]
    apply hsumMass.tsum_le_tsum _ ((summable_power_shellWeight q).mul_left _)
    intro n
    calc
      mu.real (S n) * shellWeight n ≤
          (C * (((n : ℝ) + 1) * epsilon) ^ q) * shellWeight n :=
        mul_le_mul_of_nonneg_right (hmass n) (hw n)
      _ = _ := by rw [mul_pow]; ring
  have hh := integral_mono (integrable_gaussianLikelihood mu rho hrho epsilon)
    ((hint.const_mul (Real.exp (3 / 2))).add (integrable_const c)) hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add (hint.const_mul (Real.exp (3 / 2))) (integrable_const (μ := mu) c),
    integral_const_mul, hintegral] at hh
  have hlast := (mul_le_mul_of_nonneg_left hseries (Real.exp_nonneg (3 / 2)))
  have hconst : (∫ _ : Ω, c ∂mu) = c := by simp
  rw [hconst] at hh
  apply hh.trans
  apply add_le_add _ le_rfl
  convert hlast using 1
  dsimp [powerShellConstant]
  ring


/-- Any evidence power upper bound necessarily gives the same sublevel
power upper bound, with the universal exp(1/2) loss. -/
theorem sublevel_power_of_evidence_power (hrho : Measurable rho)
    (hnonneg : ∀ x, 0 ≤ rho x) {delta K : ℝ} (q : ℕ)
    (hevidence : ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      gaussianEvidence mu rho epsilon ≤ K * epsilon ^ q) :
    ∀ t : ℝ, 0 < t → t ≤ delta →
      sublevelMass mu rho t ≤ (Real.exp (1 / 2) * K) * t ^ q := by
  intro t ht htdelta
  calc
    sublevelMass mu rho t ≤ Real.exp (1 / 2) * gaussianEvidence mu rho t :=
      sublevelMass_le_exp_half_mul_evidence mu rho hrho hnonneg ht
    _ ≤ Real.exp (1 / 2) * (K * t ^ q) :=
      mul_le_mul_of_nonneg_left (hevidence t ht htdelta) (Real.exp_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end
end VPSP.P2SublevelEvidencePowerLaw

#print axioms VPSP.P2SublevelEvidencePowerLaw.sublevelMass_le_exp_half_mul_evidence
#print axioms VPSP.P2SublevelEvidencePowerLaw.evidence_le_of_local_sublevel_power

#print axioms VPSP.P2SublevelEvidencePowerLaw.evidence_le_power_add_exponential

#print axioms VPSP.P2SublevelEvidencePowerLaw.powerShellConstant_pos
#print axioms VPSP.P2SublevelEvidencePowerLaw.sublevel_power_of_evidence_power
