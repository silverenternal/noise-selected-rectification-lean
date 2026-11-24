import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

namespace VPSP.P2HighOrderContactScaling

open MeasureTheory Set Filter Topology

noncomputable section

def monomialProfile (k : ℕ) (x : ℝ) : ℝ := Real.exp (-(x ^ k) ^ 2 / 2)

def monomialConstant (k : ℕ) : ℝ := ∫ x : ℝ, monomialProfile k x

def monomialLikelihood (k : ℕ) (epsilon x : ℝ) : ℝ :=
  Real.exp (-(x ^ k) ^ 2 / (2 * epsilon ^ 2))

theorem integrable_monomialProfile {k : ℕ} (hk : 0 < k) : Integrable (monomialProfile k) := by
  have hpos : IntegrableOn (monomialProfile k) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := ((2 * k : ℕ) : ℝ)) (s := 0) (b := 1 / 2)
      (by norm_num) (by exact_mod_cast (show 1 ≤ 2 * k by omega)) (by norm_num)
    convert h using 1
    ext x
    simp only [monomialProfile, Real.rpow_zero, one_mul, Real.rpow_natCast]
    congr 1
    rw [show 2 * k = k * 2 by omega, pow_mul]
    ring
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  convert hpos using 1
  ext x
  unfold monomialProfile
  congr 1
  rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2, pow_mul, pow_mul, neg_sq]

theorem monomialConstant_pos {k : ℕ} (hk : 0 < k) : 0 < monomialConstant k :=
  integral_exp_pos (integrable_monomialProfile hk)

theorem monomialLikelihood_eq_scaledProfile (k : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    monomialLikelihood k (s ^ k) x = monomialProfile k (s⁻¹ * x) := by
  unfold monomialLikelihood monomialProfile
  congr 1
  rw [mul_pow, inv_pow]
  field_simp

theorem integral_monomialLikelihood_pow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x : ℝ, monomialLikelihood k (s ^ k) x) = s * monomialConstant k := by
  simp_rw [monomialLikelihood_eq_scaledProfile k hs]
  rw [Measure.integral_comp_inv_mul_left, abs_of_pos hs, smul_eq_mul]
  rfl

theorem integrable_monomialLikelihood {k : ℕ} (hk : 0 < k)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) : Integrable (monomialLikelihood k epsilon) := by
  let s := epsilon ^ ((k : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos hepsilon _
  have hpow : s ^ k = epsilon := Real.rpow_inv_natCast_pow hepsilon.le hk.ne'
  have hint : Integrable (fun x => monomialLikelihood k (s ^ k) x) := by
    simp_rw [monomialLikelihood_eq_scaledProfile k hs]
    exact (integrable_monomialProfile hk).comp_mul_left' (inv_ne_zero hs.ne')
  simpa only [hpow] using hint

/-- Exact homogeneous noise scaling, with a separately proved positive,
genuinely integrable profile constant. -/
theorem integral_monomialLikelihood {k : ℕ} (hk : 0 < k)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x : ℝ, monomialLikelihood k epsilon x) =
      epsilon ^ ((k : ℝ)⁻¹) * monomialConstant k := by
  let s := epsilon ^ ((k : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos hepsilon _
  have hpow : s ^ k = epsilon := Real.rpow_inv_natCast_pow hepsilon.le hk.ne'
  simpa only [hpow] using integral_monomialLikelihood_pow k hs


/-- A bounded continuous weight has the same homogeneous power, with its
value at the contact point multiplying the positive profile constant. -/
theorem tendsto_weighted_monomial_mass {k : ℕ} (hk : 0 < k)
    (H : ℝ → ℝ) (hH : Continuous H) {B : ℝ} (hB : ∀ x, ‖H x‖ ≤ B) :
    Tendsto (fun epsilon : ℝ =>
      (∫ x : ℝ, H x * monomialLikelihood k epsilon x) / epsilon ^ ((k : ℝ)⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 (H 0 * monomialConstant k)) := by
  let scale := fun epsilon : ℝ => epsilon ^ ((k : ℝ)⁻¹)
  have hpower : 0 < (k : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hk)
  have hscale0 : Tendsto scale (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hpower.ne'] using
      (Real.continuousAt_rpow_const 0 ((k : ℝ)⁻¹) (Or.inr hpower.le)).tendsto.mono_left
        nhdsWithin_le_nhds
  let F := fun epsilon u => H (scale epsilon * u) * monomialProfile k u
  have hmeas : ∀ epsilon : ℝ, AEStronglyMeasurable (F epsilon) volume := by
    intro epsilon
    have hcont : Continuous (F epsilon) := by
      unfold F monomialProfile
      exact (hH.comp (continuous_const.mul continuous_id)).mul
        ((continuous_id.pow k |>.pow 2).neg.div_const 2 |>.rexp)
    exact hcont.aestronglyMeasurable
  have hbound : Integrable (fun u => B * monomialProfile k u) :=
    (integrable_monomialProfile hk).const_mul B
  have hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ u : ℝ, ‖F epsilon u‖ ≤ B * monomialProfile k u := by
    apply Eventually.of_forall
    intro epsilon
    apply ae_of_all
    intro u
    dsimp only [F]
    have hprofile : 0 ≤ monomialProfile k u := by
      exact Real.exp_nonneg _
    rw [norm_mul, Real.norm_of_nonneg hprofile]
    exact mul_le_mul_of_nonneg_right (hB _) (Real.exp_nonneg _)
  have hlim : ∀ᵐ u : ℝ, Tendsto (fun epsilon => F epsilon u)
      (𝓝[>] (0 : ℝ)) (𝓝 (H 0 * monomialProfile k u)) := by
    apply ae_of_all
    intro u
    have hpath : Tendsto (fun epsilon => scale epsilon * u)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa only [zero_mul] using hscale0.mul_const u
    exact (hH.continuousAt.tendsto.comp hpath).mul_const _
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (fun u => B * monomialProfile k u) (Eventually.of_forall hmeas) hdom hbound hlim
  have hlimitIntegral : (∫ u : ℝ, H 0 * monomialProfile k u) = H 0 * monomialConstant k :=
    integral_const_mul _ _
  rw [hlimitIntegral] at hdct
  apply hdct.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have heps : 0 < epsilon := hepsilon
  have hs : 0 < scale epsilon := Real.rpow_pos_of_pos heps _
  have hpow : (scale epsilon) ^ k = epsilon := Real.rpow_inv_natCast_pow heps.le hk.ne'
  have hkernel (u : ℝ) : monomialLikelihood k epsilon (scale epsilon * u) = monomialProfile k u := by
    nth_rw 1 [← hpow]
    rw [monomialLikelihood_eq_scaledProfile k hs, inv_mul_cancel_left₀ hs.ne']
  have hchange := Measure.integral_comp_mul_left
    (fun x => H x * monomialLikelihood k epsilon x) (scale epsilon)
  simp_rw [hkernel] at hchange
  rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at hchange
  simpa only [F, scale, div_eq_mul_inv, mul_comm] using hchange

/-- Fixed normalized N(0,1) prior, written in displacement from a contact
point a; the coordinate translation is recorded separately below. -/
def gaussianPriorMonomialMass (k : ℕ) (a epsilon : ℝ) : ℝ :=
  ∫ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 (a + u) * monomialLikelihood k epsilon u

theorem gaussianPriorMonomialMass_eq_physical (k : ℕ) (a epsilon : ℝ) :
    gaussianPriorMonomialMass k a epsilon =
      ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x * monomialLikelihood k epsilon (x - a) := by
  have h := integral_add_left_eq_self (μ := volume)
    (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x * monomialLikelihood k epsilon (x - a)) a
  simpa only [gaussianPriorMonomialMass, add_sub_cancel_left] using h

theorem tendsto_gaussianPriorMonomialMass {k : ℕ} (hk : 0 < k) (a : ℝ) :
    Tendsto (fun epsilon : ℝ => gaussianPriorMonomialMass k a epsilon / epsilon ^ ((k : ℝ)⁻¹))
      (𝓝[>] (0 : ℝ))
      (𝓝 (ProbabilityTheory.gaussianPDFReal 0 1 a * monomialConstant k)) := by
  have hcont : Continuous (fun u => ProbabilityTheory.gaussianPDFReal 0 1 (a + u)) := by
    unfold ProbabilityTheory.gaussianPDFReal
    fun_prop
  have hbound : ∀ u : ℝ, ‖ProbabilityTheory.gaussianPDFReal 0 1 (a + u)‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have he : Real.exp (-(a + u) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹)
  simpa only [add_zero, gaussianPriorMonomialMass] using
    tendsto_weighted_monomial_mass hk _ hcont hbound

theorem gaussianPriorMonomialCoefficient_pos {k : ℕ} (hk : 0 < k) (a : ℝ) :
    0 < ProbabilityTheory.gaussianPDFReal 0 1 a * monomialConstant k :=
  mul_pos (ProbabilityTheory.gaussianPDFReal_pos _ _ _ one_ne_zero) (monomialConstant_pos hk)

end
end VPSP.P2HighOrderContactScaling

#print axioms VPSP.P2HighOrderContactScaling.integrable_monomialProfile
#print axioms VPSP.P2HighOrderContactScaling.monomialConstant_pos
#print axioms VPSP.P2HighOrderContactScaling.integral_monomialLikelihood
#print axioms VPSP.P2HighOrderContactScaling.integrable_monomialLikelihood

#print axioms VPSP.P2HighOrderContactScaling.tendsto_weighted_monomial_mass
#print axioms VPSP.P2HighOrderContactScaling.tendsto_gaussianPriorMonomialMass
#print axioms VPSP.P2HighOrderContactScaling.gaussianPriorMonomialCoefficient_pos
