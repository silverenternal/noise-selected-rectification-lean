import Research.NoiseSelectedRectification.RadialTwistBalancedAngularRetention
import Research.NoiseSelectedRectification.RadialTwistOUContractedSurjectivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# True phase-selected preimages at contracted balance

At exact balance the global coercivity coefficient vanishes, but the radial
map is not bounded when the twist is nonzero.  Every even-phase peak is
followed by an odd-phase zero.  The intermediate value theorem therefore
produces a genuine radial preimage for every target radius below that peak.

This is the CM3 replacement for off-balance surjectivity.  A later compact-box
lemma will select the first sufficiently high peak and quantify its radius.
-/

namespace VPSP.RadialTwistBalancedRadialPreimage

open Set
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistOUContractedRadialSurjectivity
open VPSP.RadialTwistOUContractedSurjectivity
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistBalancedPhaseGeometry

noncomputable section

def positiveAlignedRadiusSq (κ : ℝ) (n : ℕ) : ℝ :=
  4 + (2 * (n : ℝ) * Real.pi) / κ

theorem positiveAlignedRadiusSq_nonneg
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    0 ≤ positiveAlignedRadiusSq κ n := by
  unfold positiveAlignedRadiusSq
  positivity

theorem positiveAlignedRadiusSq_le_positiveCausticRadiusSq
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    positiveAlignedRadiusSq κ n ≤ positiveCausticRadiusSq κ n := by
  unfold positiveAlignedRadiusSq positiveCausticRadiusSq
  have := Real.pi_pos
  rw [add_le_add_iff_left]
  rw [div_le_div_iff_of_pos_right hκ]
  nlinarith

theorem balanced_radialOutput_at_positiveAligned
    {κ c : ℝ} (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (n : ℕ) :
    contractedRadialOutputModulus κ c (contractedBalanceTime c)
        (Real.sqrt (positiveAlignedRadiusSq κ n)) =
      2 * contractedBalanceTime c *
        Real.sqrt (positiveAlignedRadiusSq κ n) := by
  let t := contractedBalanceTime c
  let E := positiveAlignedRadiusSq κ n
  have ht : 0 < t := contractedBalanceTime_pos hc0 hc1
  have hE : 0 ≤ E := positiveAlignedRadiusSq_nonneg hκ n
  have hphase : affineProfile κ ((Real.sqrt E) ^ 2) =
      (n : ℝ) * (2 * Real.pi) := by
    rw [Real.sq_sqrt hE]
    dsimp [E, positiveAlignedRadiusSq]
    unfold affineProfile
    field_simp [ne_of_gt hκ]
    ring
  have hbalance : contractedIdentityCoefficient c t = t :=
    contractedIdentityCoefficient_balanceTime hc0 hc1
  unfold contractedRadialOutputModulus
  rw [hbalance, hphase, Real.cos_nat_mul_two_pi]
  have hsqrt : Real.sqrt (4 * t ^ 2) = 2 * t := by
    have hsq : 4 * t ^ 2 = (2 * t) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg]
    positivity
  rw [show t ^ 2 + t ^ 2 + 2 * t * t * 1 = 4 * t ^ 2 by ring, hsqrt]

theorem balanced_radialOutput_at_positiveCaustic
    {κ c : ℝ} (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (n : ℕ) :
    contractedRadialOutputModulus κ c (contractedBalanceTime c)
        (Real.sqrt (positiveCausticRadiusSq κ n)) = 0 := by
  let t := contractedBalanceTime c
  let R := positiveCausticRadiusSq κ n
  have hR : 0 ≤ R := by linarith [positiveCausticRadiusSq_ge_four hκ n]
  have hphase : affineProfile κ ((Real.sqrt R) ^ 2) =
      (n : ℝ) * (2 * Real.pi) + Real.pi := by
    rw [Real.sq_sqrt hR]
    dsimp [R, positiveCausticRadiusSq]
    unfold affineProfile
    field_simp [ne_of_gt hκ]
    ring
  have hbalance : contractedIdentityCoefficient c t = t :=
    contractedIdentityCoefficient_balanceTime hc0 hc1
  change contractedRadialOutputModulus κ c t (Real.sqrt R) = 0
  unfold contractedRadialOutputModulus
  rw [hbalance, hphase, Real.cos_nat_mul_two_pi_add_pi]
  rw [show t ^ 2 + t ^ 2 + 2 * t * t * -1 = 0 by ring]
  simp

/-- Exact peak height for physical parameters, without imposing exact
balance. -/
theorem radialOutput_at_positiveAligned
    {κ c t : ℝ} (hκ : 0 < κ) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    contractedRadialOutputModulus κ c t
        (Real.sqrt (positiveAlignedRadiusSq κ n)) =
      (contractedIdentityCoefficient c t + t) *
        Real.sqrt (positiveAlignedRadiusSq κ n) := by
  let a := contractedIdentityCoefficient c t
  let E := positiveAlignedRadiusSq κ n
  have ha : 0 ≤ a := contractedIdentityCoefficient_nonneg hc1 ht0 ht1
  have hE : 0 ≤ E := positiveAlignedRadiusSq_nonneg hκ n
  have hphase : affineProfile κ ((Real.sqrt E) ^ 2) =
      (n : ℝ) * (2 * Real.pi) := by
    rw [Real.sq_sqrt hE]
    dsimp [E, positiveAlignedRadiusSq]
    unfold affineProfile
    field_simp [ne_of_gt hκ]
    ring
  unfold contractedRadialOutputModulus
  rw [hphase, Real.cos_nat_mul_two_pi]
  change Real.sqrt (a ^ 2 + t ^ 2 + 2 * a * t * 1) * Real.sqrt E = _
  rw [show a ^ 2 + t ^ 2 + 2 * a * t * 1 = (a + t) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (add_nonneg ha ht0)]

/-- Exact odd-phase valley height throughout the balance neighbourhood. -/
theorem radialOutput_at_positiveCaustic
    {κ c t : ℝ} (hκ : 0 < κ) (n : ℕ) :
    contractedRadialOutputModulus κ c t
        (Real.sqrt (positiveCausticRadiusSq κ n)) =
      |contractedIdentityCoefficient c t - t| *
        Real.sqrt (positiveCausticRadiusSq κ n) := by
  let a := contractedIdentityCoefficient c t
  let R := positiveCausticRadiusSq κ n
  have hR : 0 ≤ R := by linarith [positiveCausticRadiusSq_ge_four hκ n]
  have hphase : affineProfile κ ((Real.sqrt R) ^ 2) =
      (n : ℝ) * (2 * Real.pi) + Real.pi := by
    rw [Real.sq_sqrt hR]
    dsimp [R, positiveCausticRadiusSq]
    unfold affineProfile
    field_simp [ne_of_gt hκ]
    ring
  unfold contractedRadialOutputModulus
  rw [hphase, Real.cos_nat_mul_two_pi_add_pi]
  change Real.sqrt (a ^ 2 + t ^ 2 + 2 * a * t * -1) * Real.sqrt R = _
  rw [show a ^ 2 + t ^ 2 + 2 * a * t * -1 = (a - t) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]

/-- The genuine near-balance phase bracket.  A target radius lying between
one even peak and the following odd valley has an actual radial preimage in
that half-period. -/
theorem exists_radius_between_nearBalance_peak_and_valley
    {κ c t rho : ℝ} (hκ : 0 < κ) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ)
    (hvalley : |contractedIdentityCoefficient c t - t| *
        Real.sqrt (positiveCausticRadiusSq κ n) ≤ rho)
    (hpeak : rho ≤ (contractedIdentityCoefficient c t + t) *
        Real.sqrt (positiveAlignedRadiusSq κ n)) :
    ∃ r ∈ Set.Icc
        (Real.sqrt (positiveAlignedRadiusSq κ n))
        (Real.sqrt (positiveCausticRadiusSq κ n)),
      contractedRadialOutputModulus κ c t r = rho := by
  have horder := positiveAlignedRadiusSq_le_positiveCausticRadiusSq hκ n
  have hsqrtOrder := Real.sqrt_le_sqrt horder
  have hlow := radialOutput_at_positiveCaustic (c := c) (t := t) hκ n
  have hhigh := radialOutput_at_positiveAligned hκ hc1 ht0 ht1 n
  have hrange : rho ∈ Set.Icc
      (contractedRadialOutputModulus κ c t
        (Real.sqrt (positiveCausticRadiusSq κ n)))
      (contractedRadialOutputModulus κ c t
        (Real.sqrt (positiveAlignedRadiusSq κ n))) := by
    rw [hlow, hhigh]
    exact ⟨hvalley, hpeak⟩
  exact intermediate_value_Icc' hsqrtOrder
    (continuous_contractedRadialOutputModulus κ c t).continuousOn hrange

/-- Actual scalar preimage between one even-phase peak and the following
odd-phase caustic. -/
theorem exists_balanced_radius_between_peak_and_caustic
    {κ c rho : ℝ} (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hrho : 0 ≤ rho) (n : ℕ)
    (hpeak : rho ≤ 2 * contractedBalanceTime c *
      Real.sqrt (positiveAlignedRadiusSq κ n)) :
    ∃ r ∈ Set.Icc
        (Real.sqrt (positiveAlignedRadiusSq κ n))
        (Real.sqrt (positiveCausticRadiusSq κ n)),
      contractedRadialOutputModulus κ c (contractedBalanceTime c) r = rho := by
  have horder := positiveAlignedRadiusSq_le_positiveCausticRadiusSq hκ n
  have hsqrtOrder :
      Real.sqrt (positiveAlignedRadiusSq κ n) ≤
        Real.sqrt (positiveCausticRadiusSq κ n) := Real.sqrt_le_sqrt horder
  have hlow := balanced_radialOutput_at_positiveCaustic hκ hc0 hc1 n
  have hhigh := balanced_radialOutput_at_positiveAligned hκ hc0 hc1 n
  have hrange : rho ∈ Set.Icc
      (contractedRadialOutputModulus κ c (contractedBalanceTime c)
        (Real.sqrt (positiveCausticRadiusSq κ n)))
      (contractedRadialOutputModulus κ c (contractedBalanceTime c)
        (Real.sqrt (positiveAlignedRadiusSq κ n))) := by
    rw [hlow, hhigh]
    exact ⟨hrho, hpeak⟩
  exact intermediate_value_Icc' hsqrtOrder
    (continuous_contractedRadialOutputModulus κ c
      (contractedBalanceTime c)).continuousOn hrange

/-- Vector lift of the phase-selected radial root.  This retains all radial
folding and claims neither uniqueness nor a global inverse. -/
theorem exists_balanced_vector_preimage_below_caustic
    {κ c : ℝ} (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (z : ℝ × ℝ) (n : ℕ)
    (hpeak : Real.sqrt (radiusSquared z) ≤
      2 * contractedBalanceTime c *
        Real.sqrt (positiveAlignedRadiusSq κ n)) :
    ∃ x : ℝ × ℝ,
      ouContractedInterpolation κ c (contractedBalanceTime c) x = z ∧
      radiusSquared x ≤ positiveCausticRadiusSq κ n := by
  have hz0 : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  obtain ⟨r, hr, hout⟩ := exists_balanced_radius_between_peak_and_caustic
    hκ hc0 hc1 (Real.sqrt_nonneg _) n hpeak
  let u : ℝ × ℝ := (r, 0)
  have henergy :
      radiusSquared (ouContractedInterpolation κ c
        (contractedBalanceTime c) u) = radiusSquared z := by
    have hsq := sq_contractedRadialOutputModulus
      (κ := κ) (c := c) (t := contractedBalanceTime c) (r := r)
      hc1.le (contractedBalanceTime_pos hc0 hc1).le
      (contractedBalanceTime_lt_one hc0 hc1).le
    rw [hout, Real.sq_sqrt hz0] at hsq
    simpa [u, radiusSquared] using hsq.symm
  obtain ⟨phi, hphi⟩ := exists_rotate_eq_of_radiusSquared_eq henergy
  refine ⟨rotate phi u, ?_, ?_⟩
  · rw [ouContractedInterpolation_rotate]
    exact hphi
  · rw [radiusSquared_rotate]
    dsimp [u, radiusSquared]
    norm_num
    have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr.1
    have hR0 : 0 ≤ Real.sqrt (positiveCausticRadiusSq κ n) := Real.sqrt_nonneg _
    calc
      r ^ 2 ≤ (Real.sqrt (positiveCausticRadiusSq κ n)) ^ 2 :=
        (sq_le_sq₀ hr0 hR0).2 hr.2
      _ = positiveCausticRadiusSq κ n :=
        Real.sq_sqrt (by linarith [positiveCausticRadiusSq_ge_four hκ n])

/-- The first even phase above the requested target scale has a following
caustic whose squared radius is bounded by a quadratic function of the target
radius.  `Nat.ceil` makes the branch selection explicit. -/
theorem exists_phase_peak_with_quadratic_caustic_budget
    {κ t rho : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hrho : 0 ≤ rho) :
    ∃ n : ℕ,
      rho ≤ 2 * t * Real.sqrt (positiveAlignedRadiusSq κ n) ∧
      positiveCausticRadiusSq κ n <
        4 + rho ^ 2 / (4 * t ^ 2) + 3 * Real.pi / κ := by
  let q : ℝ := κ * rho ^ 2 / (8 * Real.pi * t ^ 2)
  let n : ℕ := ⌈q⌉₊
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hnLower : q ≤ (n : ℝ) := by
    exact Nat.le_ceil q
  have hnUpper : (n : ℝ) < q + 1 := by
    exact Nat.ceil_lt_add_one hq0
  have hE0 : 0 ≤ positiveAlignedRadiusSq κ n :=
    positiveAlignedRadiusSq_nonneg hκ n
  have hE : rho ^ 2 / (4 * t ^ 2) ≤
      positiveAlignedRadiusSq κ n := by
    dsimp [q, n] at hnLower
    unfold positiveAlignedRadiusSq
    have hfac : 0 ≤ 2 * Real.pi / κ := by positivity
    have hmul := mul_le_mul_of_nonneg_right hnLower hfac
    field_simp [ne_of_gt hκ, ne_of_gt ht] at hmul ⊢
    nlinarith [Real.pi_pos]
  have hpeakSq : rho ^ 2 ≤
      (2 * t * Real.sqrt (positiveAlignedRadiusSq κ n)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hE0]
    have ht2 : 0 < 4 * t ^ 2 := by positivity
    have hraw := (div_le_iff₀ ht2).mp hE
    nlinarith
  have hpeak : rho ≤
      2 * t * Real.sqrt (positiveAlignedRadiusSq κ n) :=
    (sq_le_sq₀ hrho (by positivity)).1 hpeakSq
  have hbudget : positiveCausticRadiusSq κ n <
      4 + rho ^ 2 / (4 * t ^ 2) + 3 * Real.pi / κ := by
    dsimp [q, n] at hnUpper
    unfold positiveCausticRadiusSq
    have hfac : 0 < 2 * Real.pi / κ := by positivity
    have hmul := mul_lt_mul_of_pos_right hnUpper hfac
    field_simp [ne_of_gt hκ, ne_of_gt ht] at hmul ⊢
    nlinarith [Real.pi_pos]
  exact ⟨n, hpeak, hbudget⟩

/-- Exact-balance vector surjectivity with an explicit quadratic source
budget.  This is the phase-selected analogue of the off-balance inverse
budget and remains valid precisely where that inverse estimate degenerates. -/
theorem exists_balanced_vector_preimage_with_quadratic_budget
    {κ c : ℝ} (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (z : ℝ × ℝ) :
    ∃ x : ℝ × ℝ,
      ouContractedInterpolation κ c (contractedBalanceTime c) x = z ∧
      radiusSquared x <
        4 + radiusSquared z /
            (4 * contractedBalanceTime c ^ 2) + 3 * Real.pi / κ := by
  have hz0 : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  have ht := contractedBalanceTime_pos hc0 hc1
  obtain ⟨n, hpeak, hbudget⟩ :=
    exists_phase_peak_with_quadratic_caustic_budget hκ ht
      (Real.sqrt_nonneg (radiusSquared z))
  obtain ⟨x, hx, hxR⟩ := exists_balanced_vector_preimage_below_caustic
    hκ hc0 hc1 z n hpeak
  refine ⟨x, hx, hxR.trans_lt ?_⟩
  simpa [Real.sq_sqrt hz0] using hbudget

end

end VPSP.RadialTwistBalancedRadialPreimage

#print axioms VPSP.RadialTwistBalancedRadialPreimage.balanced_radialOutput_at_positiveAligned
#print axioms VPSP.RadialTwistBalancedRadialPreimage.balanced_radialOutput_at_positiveCaustic
#print axioms VPSP.RadialTwistBalancedRadialPreimage.radialOutput_at_positiveAligned
#print axioms VPSP.RadialTwistBalancedRadialPreimage.radialOutput_at_positiveCaustic
#print axioms VPSP.RadialTwistBalancedRadialPreimage.exists_radius_between_nearBalance_peak_and_valley
#print axioms VPSP.RadialTwistBalancedRadialPreimage.exists_balanced_radius_between_peak_and_caustic
#print axioms VPSP.RadialTwistBalancedRadialPreimage.exists_balanced_vector_preimage_below_caustic
#print axioms VPSP.RadialTwistBalancedRadialPreimage.exists_phase_peak_with_quadratic_caustic_budget
#print axioms VPSP.RadialTwistBalancedRadialPreimage.exists_balanced_vector_preimage_with_quadratic_budget
