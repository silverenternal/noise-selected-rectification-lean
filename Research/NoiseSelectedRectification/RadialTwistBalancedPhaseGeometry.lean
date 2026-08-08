import Research.NoiseSelectedRectification.RadialTwistOUContractedBalanceTime
import Research.NoiseSelectedRectification.RadialTwistCausticRadiusSummability

/-!
# Exact phase geometry on the contracted balance strip

This file starts CM3 from the actual radial energy of the positive-noise
centre.  It exposes the good-phase and odd-`π` contributions without importing
the off-balance inverse or its denominator.  It also proves that both the
zeroth and source-first-moment Gaussian weights of the positive caustic tail
are summable.

The results here are geometric and measure-weight atoms.  They do not yet
assert the final posterior quotient: angular likelihood retention and a
uniform treatment of the small-`t`/small-`κ` degeneracies remain separate.
-/

namespace VPSP.RadialTwistBalancedPhaseGeometry

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistCausticRadiusSummability

noncomputable section

/-- The exact squared radial multiplier of the contracted centre. -/
def contractedPhaseEnergyCoefficient (c t theta : ℝ) : ℝ :=
  contractedIdentityCoefficient c t ^ 2 + t ^ 2 +
    2 * contractedIdentityCoefficient c t * t * Real.cos theta

/-- Exact good/bad phase splitting.  The first term is the balance defect;
the second is the retained half-angle energy. -/
theorem contractedPhaseEnergyCoefficient_eq_gap_add_halfAngle
    (c t theta : ℝ) :
    contractedPhaseEnergyCoefficient c t theta =
      (contractedIdentityCoefficient c t - t) ^ 2 +
        4 * contractedIdentityCoefficient c t * t *
          Real.cos (theta / 2) ^ 2 := by
  have hcos := Real.cos_two_mul (theta / 2)
  have htwo : 2 * (theta / 2) = theta := by ring
  rw [htwo] at hcos
  unfold contractedPhaseEnergyCoefficient
  nlinarith

/-- At exact balance, only the half-angle phase energy remains. -/
theorem contractedPhaseEnergyCoefficient_balanceTime
    {c theta : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    contractedPhaseEnergyCoefficient c (contractedBalanceTime c) theta =
      4 * contractedBalanceTime c ^ 2 * Real.cos (theta / 2) ^ 2 := by
  rw [contractedPhaseEnergyCoefficient_eq_gap_add_halfAngle,
    contractedIdentityCoefficient_balanceTime hc0 hc1]
  ring

/-- The half-angle split is the actual output energy identity, not merely an
auxiliary scalar formula.  It remains valid throughout a balance strip. -/
theorem radiusSquared_ouContractedInterpolation_eq_gap_add_halfAngle
    (κ c t : ℝ) (x : ℝ × ℝ) :
    radiusSquared (ouContractedInterpolation κ c t x) =
      ((contractedIdentityCoefficient c t - t) ^ 2 +
        4 * contractedIdentityCoefficient c t * t *
          Real.cos (affineProfile κ (radiusSquared x) / 2) ^ 2) *
        radiusSquared x := by
  rw [radiusSquared_ouContractedInterpolation]
  change contractedPhaseEnergyCoefficient c t
      (affineProfile κ (radiusSquared x)) * radiusSquared x = _
  rw [contractedPhaseEnergyCoefficient_eq_gap_add_halfAngle]

def goodHalfAnglePhase (κ sigma : ℝ) (x : ℝ × ℝ) : Prop :=
  sigma ≤ |Real.cos (affineProfile κ (radiusSquared x) / 2)|

/-- On the good-phase complement, the actual centre retains a coercive radial
energy even when the balance defect itself vanishes. -/
theorem goodHalfAnglePhase_energy_lower
    {κ c t sigma : ℝ} (hc1 : c ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hsigma : 0 ≤ sigma) {x : ℝ × ℝ}
    (hgood : goodHalfAnglePhase κ sigma x) :
    4 * contractedIdentityCoefficient c t * t * sigma ^ 2 *
        radiusSquared x ≤
      radiusSquared (ouContractedInterpolation κ c t x) := by
  have ha : 0 ≤ contractedIdentityCoefficient c t :=
    contractedIdentityCoefficient_nonneg hc1 ht0 ht1
  have hR : 0 ≤ radiusSquared x := by
    unfold radiusSquared
    positivity
  have hsigmaSq : sigma ^ 2 ≤
      Real.cos (affineProfile κ (radiusSquared x) / 2) ^ 2 := by
    simpa only [sq_abs] using
      ((sq_le_sq₀ hsigma (abs_nonneg _)).2 hgood)
  rw [radiusSquared_ouContractedInterpolation_eq_gap_add_halfAngle]
  have hphase :
      4 * contractedIdentityCoefficient c t * t * sigma ^ 2 ≤
        4 * contractedIdentityCoefficient c t * t *
          Real.cos (affineProfile κ (radiusSquared x) / 2) ^ 2 := by
    exact mul_le_mul_of_nonneg_left hsigmaSq (by positivity)
  have hgap : 0 ≤ (contractedIdentityCoefficient c t - t) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hR hgap]

/-- Product-norm coercivity recovered from the retained good-phase energy. -/
theorem goodHalfAnglePhase_norm_lower
    {κ c t sigma : ℝ} (hc1 : c ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hsigma : 0 ≤ sigma) {x : ℝ × ℝ}
    (hgood : goodHalfAnglePhase κ sigma x) :
    Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * ‖x‖ ≤
      ‖ouContractedInterpolation κ c t x‖ := by
  let a := contractedIdentityCoefficient c t
  let G := ouContractedInterpolation κ c t x
  have ha : 0 ≤ a := contractedIdentityCoefficient_nonneg hc1 ht0 ht1
  have hcoef : 0 ≤ 2 * a * t := by positivity
  have henergy := goodHalfAnglePhase_energy_lower
    hc1 ht0 ht1 hsigma hgood
  have hxbridge := productNormSq_le_radiusSquared x
  have hGbridge := radiusSquared_le_two_productNormSq G
  have hscaled : 4 * a * t * sigma ^ 2 * ‖x‖ ^ 2 ≤ radiusSquared G := by
    have hmult : 0 ≤ 4 * a * t * sigma ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left hxbridge hmult).trans (by
      simpa [a, G, mul_assoc] using henergy)
  have hsqrt := Real.sq_sqrt hcoef
  have hleft0 : 0 ≤ Real.sqrt (2 * a * t) * sigma * ‖x‖ := by positivity
  have hright0 : 0 ≤ ‖G‖ := norm_nonneg G
  have hbound : 2 * a * t * sigma ^ 2 * ‖x‖ ^ 2 ≤ ‖G‖ ^ 2 := by
    nlinarith [hscaled, hGbridge]
  have hleftSq :
      (Real.sqrt (2 * a * t) * sigma * ‖x‖) ^ 2 =
        2 * a * t * sigma ^ 2 * ‖x‖ ^ 2 := by
    rw [mul_pow, mul_pow, hsqrt]
  have hsquare :
      (Real.sqrt (2 * a * t) * sigma * ‖x‖) ^ 2 ≤ ‖G‖ ^ 2 := by
    rw [hleftSq]
    exact hbound
  have hnorm := (sq_le_sq₀ hleft0 hright0).mp hsquare
  simpa [a, G] using hnorm

/-- Good phases give the actual likelihood-distance separation required for
the complementary numerator tail. -/
theorem goodHalfAnglePhase_tail_separation
    {κ c t sigma : ℝ} (hc1 : c ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hsigma : 0 ≤ sigma) {x z : ℝ × ℝ}
    (hgood : goodHalfAnglePhase κ sigma x)
    (htail : 2 * ‖z‖ ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * ‖x‖) :
    (Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * ‖x‖ / 2) ^ 2 ≤
      radiusSquared (z - ouContractedInterpolation κ c t x) := by
  let L := Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * ‖x‖
  let G := ouContractedInterpolation κ c t x
  have hcenter : L ≤ ‖G‖ := by
    simpa [L, G] using goodHalfAnglePhase_norm_lower
      hc1 ht0 ht1 hsigma hgood
  have hreverse := norm_sub_norm_le G z
  rw [norm_sub_rev] at hreverse
  have hdist : L / 2 ≤ ‖z - G‖ := by
    change 2 * ‖z‖ ≤ L at htail
    linarith
  have hL0 : 0 ≤ L := by
    dsimp [L]
    positivity
  have hsquare : (L / 2) ^ 2 ≤ ‖z - G‖ ^ 2 :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hdist
  exact hsquare.trans (by
    simpa [G] using productNormSq_le_radiusSquared (z - G))

/-- Squared-radius levels with even phase `2nπ`; these are the centres of the
good phase lobes adjacent to the odd-`π` caustics. -/
def integerAlignedRadiusSq (κ : ℝ) (n : ℤ) : ℝ :=
  4 + ((n : ℝ) * (2 * Real.pi)) / κ

theorem affineProfile_integerAlignedRadiusSq
    {κ : ℝ} (hκ : κ ≠ 0) (n : ℤ) :
    affineProfile κ (integerAlignedRadiusSq κ n) =
      (n : ℝ) * (2 * Real.pi) := by
  unfold affineProfile integerAlignedRadiusSq
  field_simp [hκ]
  ring

theorem affineProfile_integerCausticRadiusSq
    {κ : ℝ} (hκ : κ ≠ 0) (n : ℤ) :
    affineProfile κ (integerCausticRadiusSq κ n) =
      (n : ℝ) * (2 * Real.pi) + Real.pi := by
  unfold affineProfile integerCausticRadiusSq
  field_simp [hκ]
  ring

/-- Exact spacing of every pair of consecutive odd-`π` squared radii. -/
theorem integerCausticRadiusSq_add_one_sub
    {κ : ℝ} (hκ : κ ≠ 0) (n : ℤ) :
    integerCausticRadiusSq κ (n + 1) - integerCausticRadiusSq κ n =
      2 * Real.pi / κ := by
  unfold integerCausticRadiusSq
  push_cast
  field_simp [hκ]
  ring

/-- The actual output energy on an odd-`π` circle is exactly the balance
defect squared times the source squared radius. -/
theorem radiusSquared_ouContractedInterpolation_integerCaustic
    {κ c t : ℝ} (hκ : κ ≠ 0) (n : ℤ) (x : ℝ × ℝ)
    (hx : radiusSquared x = integerCausticRadiusSq κ n) :
    radiusSquared (ouContractedInterpolation κ c t x) =
      (contractedIdentityCoefficient c t - t) ^ 2 * radiusSquared x := by
  rw [radiusSquared_ouContractedInterpolation, hx,
    affineProfile_integerCausticRadiusSq hκ,
    Real.cos_int_mul_two_pi_add_pi]
  ring

/-- The adjacent even-phase circle has the maximal multiplier `(a+t)²`. -/
theorem radiusSquared_ouContractedInterpolation_integerAligned
    {κ c t : ℝ} (hκ : κ ≠ 0) (n : ℤ) (x : ℝ × ℝ)
    (hx : radiusSquared x = integerAlignedRadiusSq κ n) :
    radiusSquared (ouContractedInterpolation κ c t x) =
      (contractedIdentityCoefficient c t + t) ^ 2 * radiusSquared x := by
  rw [radiusSquared_ouContractedInterpolation, hx,
    affineProfile_integerAlignedRadiusSq hκ, Real.cos_int_mul_two_pi]
  ring

/-- The positive caustic tail has summable Gaussian source-first-moment
weights.  This complements the already proved zeroth-moment series and is the
series needed when `‖x‖` is retained in the true posterior numerator. -/
theorem summable_sqrt_positiveCausticRadiusSq_mul_exp_half
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (fun n : ℕ =>
      Real.sqrt (positiveCausticRadiusSq κ n) *
        Real.exp (-(positiveCausticRadiusSq κ n) / 2)) := by
  let q : ℝ := Real.pi / κ
  let C : ℝ := Real.exp (-2 - q / 2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hzero : Summable (fun n : ℕ => Real.exp (-q * (n : ℝ))) := by
    simpa only [pow_zero, one_mul, neg_mul] using
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hq)
  have hone : Summable (fun n : ℕ =>
      (n : ℝ) * Real.exp (-q * (n : ℝ))) := by
    simpa only [pow_one] using (Real.summable_pow_mul_exp_neg_nat_mul 1 hq)
  have hmajorant : Summable (fun n : ℕ =>
      positiveCausticRadiusSq κ n *
        Real.exp (-(positiveCausticRadiusSq κ n) / 2)) := by
    have hsum := (hzero.mul_left ((4 + q) * C)).add
      (hone.mul_left (2 * q * C))
    refine hsum.congr ?_
    intro n
    have hexp :
        Real.exp (-(positiveCausticRadiusSq κ n) / 2) =
          C * Real.exp (-q * (n : ℝ)) := by
      dsimp [C, q]
      rw [← Real.exp_add]
      congr 1
      unfold positiveCausticRadiusSq
      field_simp [ne_of_gt hκ]
      ring
    rw [hexp]
    dsimp [q]
    unfold positiveCausticRadiusSq
    ring
  apply hmajorant.of_nonneg_of_le
  · intro n
    positivity
  · intro n
    have hR : 4 ≤ positiveCausticRadiusSq κ n :=
      positiveCausticRadiusSq_ge_four hκ n
    have hR0 : 0 ≤ positiveCausticRadiusSq κ n := by linarith
    have hsqrt : Real.sqrt (positiveCausticRadiusSq κ n) ≤
        positiveCausticRadiusSq κ n := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith
      · nlinarith
    exact mul_le_mul_of_nonneg_right hsqrt (Real.exp_nonneg _)

/-- Scalar first-moment envelope for a squared-radius tube of half-width `w`
about the `n`th positive caustic.  The factor `2w` is its radial-coordinate
length. -/
def badTubeFirstMomentUpper (κ w : ℝ) (n : ℕ) : ℝ :=
  2 * w * Real.sqrt (positiveCausticRadiusSq κ n + w) *
    Real.exp (-(positiveCausticRadiusSq κ n - w) / 2)

def badTubeMassUpper (κ w : ℝ) (n : ℕ) : ℝ :=
  2 * w * Real.exp (-(positiveCausticRadiusSq κ n - w) / 2)

def positiveCausticTube (κ w : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc (positiveCausticRadiusSq κ n - w)
    (positiveCausticRadiusSq κ n + w)

/-- Adjacent bad-phase tubes are genuinely disjoint whenever their two
half-widths fit inside the exact squared-radius spacing. -/
theorem disjoint_positiveCausticTube_succ
    {κ w : ℝ} (hκ : 0 < κ) (hwidth : 2 * w < 2 * Real.pi / κ)
    (n : ℕ) :
    Disjoint (positiveCausticTube κ w n)
      (positiveCausticTube κ w (n + 1)) := by
  rw [Set.disjoint_left]
  intro R hRn hRsucc
  rcases hRn with ⟨_hRnLower, hRnUpper⟩
  rcases hRsucc with ⟨hRsuccLower, _hRsuccUpper⟩
  have hgap := positiveCausticRadiusSq_succ_sub (ne_of_gt hκ) n
  linarith

/-- Fixed-width positive caustic tubes are pairwise disjoint, not merely
adjacent-disjoint.  The proof uses the affine formula for every indexed
squared radius. -/
theorem pairwise_disjoint_positiveCausticTube
    {κ w : ℝ} (hκ : 0 < κ) (hwidth : 2 * w < 2 * Real.pi / κ) :
    ∀ ⦃m n : ℕ⦄, m ≠ n →
      Disjoint (positiveCausticTube κ w m)
        (positiveCausticTube κ w n) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · rw [Set.disjoint_left]
    intro R hm hn
    rcases hm with ⟨_hmLower, hmUpper⟩
    rcases hn with ⟨hnLower, _hnUpper⟩
    have hnat : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    have hgap :
        2 * Real.pi / κ ≤
          positiveCausticRadiusSq κ n - positiveCausticRadiusSq κ m := by
      unfold positiveCausticRadiusSq
      have hscale : 0 ≤ 2 * Real.pi / κ := by positivity
      have hmul := mul_le_mul_of_nonneg_right hnat hscale
      field_simp [ne_of_gt hκ] at hmul ⊢
      nlinarith [Real.pi_pos]
    linarith
  · have hdisj : Disjoint (positiveCausticTube κ w n)
        (positiveCausticTube κ w m) := by
      rw [Set.disjoint_left]
      intro R hn hm
      rcases hn with ⟨_hnLower, hnUpper⟩
      rcases hm with ⟨hmLower, _hmUpper⟩
      have hnat : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      have hgap :
          2 * Real.pi / κ ≤
            positiveCausticRadiusSq κ m - positiveCausticRadiusSq κ n := by
        unfold positiveCausticRadiusSq
        have hscale : 0 ≤ 2 * Real.pi / κ := by positivity
        have hmul := mul_le_mul_of_nonneg_right hnat hscale
        field_simp [ne_of_gt hκ] at hmul ⊢
        nlinarith [Real.pi_pos]
      linarith
    exact hdisj.symm

theorem summable_badTubeMassUpper
    {κ w : ℝ} (hκ : 0 < κ) :
    Summable (badTubeMassUpper κ w) := by
  have hbase := summable_exp_neg_positiveCausticRadiusSq_half hκ
  have hscaled := hbase.mul_left (2 * w * Real.exp (w / 2))
  refine hscaled.congr ?_
  intro n
  unfold badTubeMassUpper
  rw [show Real.exp (-(positiveCausticRadiusSq κ n - w) / 2) =
      Real.exp (w / 2) *
        Real.exp (-(positiveCausticRadiusSq κ n) / 2) by
    rw [← Real.exp_add]
    congr 1
    ring]
  ring

/-- The complete family of fixed-width bad-phase tube first-moment envelopes
is summable.  Hence its remote tail tends to zero; no caustic coercivity is
inserted. -/
theorem summable_badTubeFirstMomentUpper
    {κ w : ℝ} (hκ : 0 < κ) (hw : 0 ≤ w) :
    Summable (badTubeFirstMomentUpper κ w) := by
  have hzero := summable_exp_neg_positiveCausticRadiusSq_half hκ
  have hfirst := summable_sqrt_positiveCausticRadiusSq_mul_exp_half hκ
  have hsum : Summable (fun n : ℕ =>
      Real.sqrt (positiveCausticRadiusSq κ n) *
          Real.exp (-(positiveCausticRadiusSq κ n) / 2) +
        Real.sqrt w * Real.exp (-(positiveCausticRadiusSq κ n) / 2)) :=
    hfirst.add (hzero.mul_left (Real.sqrt w))
  have hmajor := hsum.mul_left (2 * w * Real.exp (w / 2))
  apply hmajor.of_nonneg_of_le
  · intro n
    unfold badTubeFirstMomentUpper
    positivity
  · intro n
    let R := positiveCausticRadiusSq κ n
    have hR : 0 ≤ R := by
      dsimp [R]
      linarith [positiveCausticRadiusSq_ge_four hκ n]
    have hsqrt : Real.sqrt (R + w) ≤ Real.sqrt R + Real.sqrt w := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have hR' := Real.sq_sqrt hR
        have hw' := Real.sq_sqrt hw
        nlinarith [mul_nonneg (Real.sqrt_nonneg R) (Real.sqrt_nonneg w)]
    have hexp : Real.exp (-(R - w) / 2) =
        Real.exp (w / 2) * Real.exp (-R / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [badTubeFirstMomentUpper, R]
    rw [hexp]
    have hnonneg : 0 ≤ 2 * w * Real.exp (w / 2) := by positivity
    calc
      2 * w * Real.sqrt (R + w) * (Real.exp (w / 2) * Real.exp (-R / 2)) =
          (2 * w * Real.exp (w / 2)) *
            (Real.sqrt (R + w) * Real.exp (-R / 2)) := by
            ring
      _ ≤ (2 * w * Real.exp (w / 2)) *
          ((Real.sqrt R + Real.sqrt w) * Real.exp (-R / 2)) := by
            gcongr
      _ = (2 * w * Real.exp (w / 2)) *
          (Real.sqrt R * Real.exp (-R / 2) +
            Real.sqrt w * Real.exp (-R / 2)) := by ring

/-- The envelope is an actual upper bound for the one-dimensional radial
first-moment integral across its caustic tube. -/
theorem intervalIntegral_causticTube_firstMoment_le
    {κ w : ℝ} (hw : 0 ≤ w) (n : ℕ)
    (hphysical : w ≤ positiveCausticRadiusSq κ n) :
    (∫ R : ℝ in
        (positiveCausticRadiusSq κ n - w)..
          (positiveCausticRadiusSq κ n + w),
        Real.sqrt R * Real.exp (-R / 2)) ≤
      badTubeFirstMomentUpper κ w n := by
  let Rn := positiveCausticRadiusSq κ n
  let U := Real.sqrt (Rn + w) * Real.exp (-(Rn - w) / 2)
  have hab : Rn - w ≤ Rn + w := by linarith
  have hf : IntervalIntegrable
      (fun R : ℝ => Real.sqrt R * Real.exp (-R / 2)) volume
      (Rn - w) (Rn + w) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hU : IntervalIntegrable (fun _R : ℝ => U) volume
      (Rn - w) (Rn + w) := intervalIntegrable_const
  have hpoint : ∀ R ∈ Set.Icc (Rn - w) (Rn + w),
      Real.sqrt R * Real.exp (-R / 2) ≤ U := by
    intro R hR
    change Rn - w ≤ R ∧ R ≤ Rn + w at hR
    have hR0 : 0 ≤ R := by
      have hleft : 0 ≤ Rn - w := by
        dsimp [Rn] at hphysical ⊢
        linarith
      linarith
    have hsqrt : Real.sqrt R ≤ Real.sqrt (Rn + w) :=
      Real.sqrt_le_sqrt hR.2
    have hexp : Real.exp (-R / 2) ≤ Real.exp (-(Rn - w) / 2) := by
      rw [Real.exp_le_exp]
      linarith
    exact mul_le_mul hsqrt hexp (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  have hmono := intervalIntegral.integral_mono_on hab hf hU hpoint
  have hconst : (∫ _R : ℝ in (Rn - w)..(Rn + w), U) = 2 * w * U := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hconst] at hmono
  calc
    (∫ R : ℝ in
        (positiveCausticRadiusSq κ n - w)..
          (positiveCausticRadiusSq κ n + w),
        Real.sqrt R * Real.exp (-R / 2)) ≤ 2 * w * U := by
      simpa [Rn] using hmono
    _ = badTubeFirstMomentUpper κ w n := by
      unfold badTubeFirstMomentUpper
      dsimp [U, Rn]
      ring

theorem intervalIntegral_causticTube_mass_le
    {κ w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    (∫ R : ℝ in
        (positiveCausticRadiusSq κ n - w)..
          (positiveCausticRadiusSq κ n + w),
        Real.exp (-R / 2)) ≤ badTubeMassUpper κ w n := by
  let Rn := positiveCausticRadiusSq κ n
  let U := Real.exp (-(Rn - w) / 2)
  have hab : Rn - w ≤ Rn + w := by linarith
  have hf : IntervalIntegrable (fun R : ℝ => Real.exp (-R / 2)) volume
      (Rn - w) (Rn + w) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hU : IntervalIntegrable (fun _R : ℝ => U) volume
      (Rn - w) (Rn + w) := intervalIntegrable_const
  have hpoint : ∀ R ∈ Set.Icc (Rn - w) (Rn + w),
      Real.exp (-R / 2) ≤ U := by
    intro R hR
    change Rn - w ≤ R ∧ R ≤ Rn + w at hR
    rw [Real.exp_le_exp]
    linarith
  have hmono := intervalIntegral.integral_mono_on hab hf hU hpoint
  have hconst : (∫ _R : ℝ in (Rn - w)..(Rn + w), U) = 2 * w * U := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hconst] at hmono
  calc
    (∫ R : ℝ in
        (positiveCausticRadiusSq κ n - w)..
          (positiveCausticRadiusSq κ n + w),
        Real.exp (-R / 2)) ≤ 2 * w * U := by simpa [Rn] using hmono
    _ = badTubeMassUpper κ w n := by
      unfold badTubeMassUpper
      dsimp [U, Rn]

end

end VPSP.RadialTwistBalancedPhaseGeometry

#print axioms VPSP.RadialTwistBalancedPhaseGeometry.contractedPhaseEnergyCoefficient_eq_gap_add_halfAngle
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.radiusSquared_ouContractedInterpolation_eq_gap_add_halfAngle
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.goodHalfAnglePhase_energy_lower
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.goodHalfAnglePhase_norm_lower
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.goodHalfAnglePhase_tail_separation
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.radiusSquared_ouContractedInterpolation_integerCaustic
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.radiusSquared_ouContractedInterpolation_integerAligned
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.summable_sqrt_positiveCausticRadiusSq_mul_exp_half
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.summable_badTubeFirstMomentUpper
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.summable_badTubeMassUpper
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.disjoint_positiveCausticTube_succ
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.pairwise_disjoint_positiveCausticTube
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.intervalIntegral_causticTube_firstMoment_le
#print axioms VPSP.RadialTwistBalancedPhaseGeometry.intervalIntegral_causticTube_mass_le
