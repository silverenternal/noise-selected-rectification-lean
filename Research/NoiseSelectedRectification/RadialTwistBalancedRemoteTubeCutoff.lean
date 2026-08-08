import Research.NoiseSelectedRectification.RadialTwistBalancedBadTubeMass

/-!
# Target-adaptive remote caustic cutoff

The mere summability of bad-phase tubes does not compare their tail with the
target-dependent posterior denominator.  This file selects an explicit first
remote tube and factors the shifted tail into a negative quadratic Gaussian
term at that tube times a fixed summable profile.  This is the exponent-level
input needed by the balanced conditional-moment quotient.
-/

namespace VPSP.RadialTwistBalancedRemoteTubeCutoff

open Filter Topology
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistBalancedBadTubeMass

noncomputable section

def balancedRemoteCausticIndex (kappa S rho : ℝ) : ℕ :=
  ⌈kappa * S ^ 2 * (1 + rho) ^ 2 / (2 * Real.pi)⌉₊

/-- The selected caustic lies beyond the requested quadratic source scale. -/
theorem balancedRemoteCausticIndex_lower
    {kappa S rho : ℝ} (hkappa : 0 < kappa) :
    4 + S ^ 2 * (1 + rho) ^ 2 + Real.pi / kappa ≤
      positiveCausticRadiusSq kappa
        (balancedRemoteCausticIndex kappa S rho) := by
  let q := kappa * S ^ 2 * (1 + rho) ^ 2 / (2 * Real.pi)
  let N := balancedRemoteCausticIndex kappa S rho
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg
      (mul_nonneg (mul_nonneg hkappa.le (sq_nonneg S)) (sq_nonneg (1 + rho)))
      (mul_nonneg (by norm_num) Real.pi_pos.le)
  have hceil : q ≤ (N : ℝ) := by
    dsimp [N, balancedRemoteCausticIndex]
    exact Nat.le_ceil q
  dsimp [q] at hceil
  have hraw :
      kappa * S ^ 2 * (1 + rho) ^ 2 ≤
        (N : ℝ) * (2 * Real.pi) :=
    (div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mp hceil
  have hleft :
      4 + S ^ 2 * (1 + rho) ^ 2 + Real.pi / kappa =
        (kappa * (4 + S ^ 2 * (1 + rho) ^ 2) + Real.pi) / kappa := by
    field_simp [ne_of_gt hkappa]
  have hright :
      positiveCausticRadiusSq kappa N =
        (4 * kappa + ((N : ℝ) * 2 + 1) * Real.pi) / kappa := by
    unfold positiveCausticRadiusSq
    field_simp [ne_of_gt hkappa]
  rw [hleft, hright, div_le_div_iff_of_pos_right hkappa]
  nlinarith

/-- The same explicit index does not overshoot by more than one squared-radius
period. -/
theorem balancedRemoteCausticIndex_upper
    {kappa S rho : ℝ} (hkappa : 0 < kappa) :
    positiveCausticRadiusSq kappa
        (balancedRemoteCausticIndex kappa S rho) <
      4 + S ^ 2 * (1 + rho) ^ 2 + 3 * Real.pi / kappa := by
  let q := kappa * S ^ 2 * (1 + rho) ^ 2 / (2 * Real.pi)
  let N := balancedRemoteCausticIndex kappa S rho
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg
      (mul_nonneg (mul_nonneg hkappa.le (sq_nonneg S)) (sq_nonneg (1 + rho)))
      (mul_nonneg (by norm_num) Real.pi_pos.le)
  have hceil : (N : ℝ) < q + 1 := by
    dsimp [N, balancedRemoteCausticIndex]
    exact Nat.ceil_lt_add_one hq0
  dsimp [q] at hceil
  have hraw :
      (N : ℝ) * (2 * Real.pi) <
        kappa * S ^ 2 * (1 + rho) ^ 2 + 2 * Real.pi := by
    field_simp [Real.pi_ne_zero] at hceil
    nlinarith [Real.pi_pos]
  have hleft :
      positiveCausticRadiusSq kappa N =
        (4 * kappa + ((N : ℝ) * 2 + 1) * Real.pi) / kappa := by
    unfold positiveCausticRadiusSq
    field_simp [ne_of_gt hkappa]
  have hright :
      4 + S ^ 2 * (1 + rho) ^ 2 + 3 * Real.pi / kappa =
        (kappa * (4 + S ^ 2 * (1 + rho) ^ 2) + 3 * Real.pi) / kappa := by
    field_simp [ne_of_gt hkappa]
  rw [hleft, hright, div_lt_div_iff_of_pos_right hkappa]
  nlinarith

theorem positiveCausticRadiusSq_natAdd
    {kappa : ℝ} (hkappa : kappa ≠ 0) (n N : ℕ) :
    positiveCausticRadiusSq kappa (n + N) =
      positiveCausticRadiusSq kappa N +
        (2 * Real.pi / kappa) * (n : ℝ) := by
  unfold positiveCausticRadiusSq
  push_cast
  field_simp [hkappa]
  ring_nf

/-- Fixed summable profile left after factoring out the Gaussian height at the
first remote tube.  `n+1` is a harmless majorant for `sqrt n`. -/
def remoteTubeFirstMomentProfile (kappa R w : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (R + w) +
      Real.sqrt (2 * Real.pi / kappa) * ((n : ℝ) + 1)) *
    Real.exp (-(Real.pi / kappa) * (n : ℝ))

theorem summable_remoteTubeFirstMomentProfile
    {kappa R w : ℝ} (hkappa : 0 < kappa) :
    Summable (remoteTubeFirstMomentProfile kappa R w) := by
  let q := Real.pi / kappa
  have hq : 0 < q := by dsimp [q]; positivity
  have hzero : Summable (fun n : ℕ => Real.exp (-q * (n : ℝ))) := by
    simpa only [pow_zero, one_mul, neg_mul] using
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hq)
  have hone : Summable (fun n : ℕ =>
      (n : ℝ) * Real.exp (-q * (n : ℝ))) := by
    simpa only [pow_one] using
      (Real.summable_pow_mul_exp_neg_nat_mul 1 hq)
  have hsum :=
    (hzero.mul_left (Real.sqrt (R + w) + Real.sqrt (2 * q))).add
      (hone.mul_left (Real.sqrt (2 * q)))
  refine hsum.congr ?_
  intro n
  unfold remoteTubeFirstMomentProfile
  dsimp [q]
  ring_nf

theorem actualBadTubeFirstMomentUpper_natAdd_le_factored
    {kappa w : ℝ} (hkappa : 0 < kappa) (hw : 0 ≤ w)
    (n N : ℕ) :
    actualBadTubeFirstMomentUpper kappa w (n + N) ≤
      Real.exp
          (-(positiveCausticRadiusSq kappa N - w) / 2) *
        remoteTubeFirstMomentProfile kappa
          (positiveCausticRadiusSq kappa N) w n := by
  let R := positiveCausticRadiusSq kappa N
  let q := Real.pi / kappa
  have hR : 0 ≤ R := by
    dsimp [R]
    linarith [positiveCausticRadiusSq_ge_four hkappa N]
  have hq : 0 < q := by dsimp [q]; positivity
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hshift := positiveCausticRadiusSq_natAdd (ne_of_gt hkappa) n N
  have hshift' : positiveCausticRadiusSq kappa (n + N) =
      R + 2 * q * (n : ℝ) := by
    rw [hshift]
    dsimp [R, q]
    ring
  have hsqrtn : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  have hsqrtMul : Real.sqrt (2 * q * (n : ℝ)) =
      Real.sqrt (2 * q) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * q)]
  have hsqrtAdd : Real.sqrt (R + 2 * q * (n : ℝ) + w) ≤
      Real.sqrt (R + w) + Real.sqrt (2 * q * (n : ℝ)) := by
    have hA : 0 ≤ R + w := add_nonneg hR hw
    have hB : 0 ≤ 2 * q * (n : ℝ) := by positivity
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hAsq := Real.sq_sqrt hA
      have hBsq := Real.sq_sqrt hB
      nlinarith [mul_nonneg (Real.sqrt_nonneg (R + w))
        (Real.sqrt_nonneg (2 * q * (n : ℝ)))]
  have hsqrt : Real.sqrt (R + 2 * q * (n : ℝ) + w) ≤
      Real.sqrt (R + w) + Real.sqrt (2 * q) * ((n : ℝ) + 1) := by
    calc
      Real.sqrt (R + 2 * q * (n : ℝ) + w) ≤
          Real.sqrt (R + w) + Real.sqrt (2 * q * (n : ℝ)) := hsqrtAdd
      _ = Real.sqrt (R + w) +
          Real.sqrt (2 * q) * Real.sqrt (n : ℝ) := by rw [hsqrtMul]
      _ ≤ Real.sqrt (R + w) +
          Real.sqrt (2 * q) * ((n : ℝ) + 1) := by gcongr
  have hexp :
      Real.exp (-(R + 2 * q * (n : ℝ) - w) / 2) =
        Real.exp (-(R - w) / 2) *
          Real.exp (-q * (n : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold actualBadTubeFirstMomentUpper remoteTubeFirstMomentProfile
  rw [hshift', hexp]
  dsimp [R, q]
  have hfac : 0 ≤ Real.exp
      (-(positiveCausticRadiusSq kappa N - w) / 2) := Real.exp_nonneg _
  have htail : 0 ≤ Real.exp (-(Real.pi / kappa) * (n : ℝ)) := Real.exp_nonneg _
  calc
    Real.sqrt
          (positiveCausticRadiusSq kappa N +
            2 * (Real.pi / kappa) * (n : ℝ) + w) *
        (Real.exp (-(positiveCausticRadiusSq kappa N - w) / 2) *
          Real.exp (-(Real.pi / kappa) * (n : ℝ))) ≤
      (Real.sqrt (positiveCausticRadiusSq kappa N + w) +
          Real.sqrt (2 * (Real.pi / kappa)) * ((n : ℝ) + 1)) *
        (Real.exp (-(positiveCausticRadiusSq kappa N - w) / 2) *
          Real.exp (-(Real.pi / kappa) * (n : ℝ))) := by
      gcongr
    _ = Real.exp (-(positiveCausticRadiusSq kappa N - w) / 2) *
        ((Real.sqrt (positiveCausticRadiusSq kappa N + w) +
          Real.sqrt (2 * Real.pi / kappa) * ((n : ℝ) + 1)) *
          Real.exp (-(Real.pi / kappa) * (n : ℝ))) := by ring_nf

/-- Explicit shifted-tail bound with the first remote Gaussian exponent
factored out. -/
theorem tsum_actualBadTubeFirstMomentUpper_natAdd_le_factored
    {kappa w : ℝ} (hkappa : 0 < kappa) (hw : 0 ≤ w) (N : ℕ) :
    (∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w (n + N)) ≤
      Real.exp (-(positiveCausticRadiusSq kappa N - w) / 2) *
        ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
          (positiveCausticRadiusSq kappa N) w n := by
  have hleft : Summable (fun n : ℕ =>
      actualBadTubeFirstMomentUpper kappa w (n + N)) :=
    (summable_nat_add_iff N).2
      (summable_actualBadTubeFirstMomentUpper hkappa hw)
  have hprofile := summable_remoteTubeFirstMomentProfile
    (R := positiveCausticRadiusSq kappa N) (w := w) hkappa
  have hright := hprofile.mul_left
    (Real.exp (-(positiveCausticRadiusSq kappa N - w) / 2))
  calc
    (∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w (n + N)) ≤
        ∑' n : ℕ,
          Real.exp (-(positiveCausticRadiusSq kappa N - w) / 2) *
            remoteTubeFirstMomentProfile kappa
              (positiveCausticRadiusSq kappa N) w n :=
      hleft.tsum_le_tsum
        (fun n => actualBadTubeFirstMomentUpper_natAdd_le_factored
          hkappa hw n N) hright
    _ = Real.exp (-(positiveCausticRadiusSq kappa N - w) / 2) *
        ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
          (positiveCausticRadiusSq kappa N) w n := by
      rw [tsum_mul_left]

end

end VPSP.RadialTwistBalancedRemoteTubeCutoff

#print axioms VPSP.RadialTwistBalancedRemoteTubeCutoff.balancedRemoteCausticIndex_lower
#print axioms VPSP.RadialTwistBalancedRemoteTubeCutoff.balancedRemoteCausticIndex_upper
#print axioms VPSP.RadialTwistBalancedRemoteTubeCutoff.actualBadTubeFirstMomentUpper_natAdd_le_factored
#print axioms VPSP.RadialTwistBalancedRemoteTubeCutoff.tsum_actualBadTubeFirstMomentUpper_natAdd_le_factored
