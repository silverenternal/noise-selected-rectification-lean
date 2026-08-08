import Research.NoiseSelectedRectification.RadialTwistOUContractedCoercivity

/-!
# Exact contracted balance time

The off-balance coercivity coefficient vanishes at one explicit time.  This
file identifies that time and proves uniqueness, preventing a compact-time
argument from silently pretending that the balance surface can be avoided.
It is elementary geometry, not a conditional-moment estimate.
-/

namespace VPSP.RadialTwistOUContractedBalanceTime

open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity

noncomputable section

/-- The unique time at which `(1-t)sqrt(1-c)=t`. -/
def contractedBalanceTime (c : ℝ) : ℝ :=
  ouRetainedScale c / (1 + ouRetainedScale c)

theorem contractedBalanceTime_pos
    {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1) :
    0 < contractedBalanceTime c := by
  have hq : 0 < ouRetainedScale c := by
    unfold ouRetainedScale
    positivity
  unfold contractedBalanceTime
  positivity

theorem contractedBalanceTime_lt_one
    {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1) :
    contractedBalanceTime c < 1 := by
  have hq : 0 < ouRetainedScale c := by
    unfold ouRetainedScale
    positivity
  unfold contractedBalanceTime
  rw [div_lt_one (by positivity)]
  linarith

theorem contractedIdentityCoefficient_balanceTime
    {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1) :
    contractedIdentityCoefficient c (contractedBalanceTime c) =
      contractedBalanceTime c := by
  have hq : 0 < ouRetainedScale c := by
    unfold ouRetainedScale
    positivity
  unfold contractedIdentityCoefficient contractedBalanceTime
  field_simp [ne_of_gt (show 0 < 1 + ouRetainedScale c by positivity)]
  ring

/-- There is no second balance time: the cancellation surface is a graph over
the refresh parameter. -/
theorem eq_contractedBalanceTime_of_coefficient_eq
    {c t : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1)
    (hbalance : contractedIdentityCoefficient c t = t) :
    t = contractedBalanceTime c := by
  have hq : 0 < ouRetainedScale c := by
    unfold ouRetainedScale
    positivity
  unfold contractedIdentityCoefficient at hbalance
  unfold contractedBalanceTime
  rw [eq_div_iff (ne_of_gt (show 0 < 1 + ouRetainedScale c by positivity))]
  nlinarith

/-- Exact distance from balance is affine in time.  This is the quantitative
bridge for replacing a `|a-t|<delta` strip by a time interval around the one
balance time. -/
theorem coefficient_sub_time_eq_balanceSlope_mul
    {c t : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1) :
    contractedIdentityCoefficient c t - t =
      (1 + ouRetainedScale c) * (contractedBalanceTime c - t) := by
  have hq : 0 < ouRetainedScale c := by
    unfold ouRetainedScale
    positivity
  unfold contractedIdentityCoefficient contractedBalanceTime
  field_simp [ne_of_gt (show 0 < 1 + ouRetainedScale c by positivity)]
  ring

theorem abs_coefficient_sub_time_eq_balanceSlope_mul
    {c t : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1) :
    |contractedIdentityCoefficient c t - t| =
      (1 + ouRetainedScale c) * |t - contractedBalanceTime c| := by
  rw [coefficient_sub_time_eq_balanceSlope_mul _hc0 hc1, abs_mul,
    abs_of_pos (show 0 < 1 + ouRetainedScale c by
      unfold ouRetainedScale
      positivity), abs_sub_comm]

/-- Exact conversion of the small-coercivity region into a time tube. -/
theorem abs_coefficient_sub_time_lt_iff
    {c t delta : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1) :
    |contractedIdentityCoefficient c t - t| < delta ↔
      |t - contractedBalanceTime c| < delta / (1 + ouRetainedScale c) := by
  rw [abs_coefficient_sub_time_eq_balanceSlope_mul _hc0 hc1]
  have hpos : 0 < 1 + ouRetainedScale c := by
    unfold ouRetainedScale
    positivity
  have h := (lt_div_iff₀ hpos :
    |t - contractedBalanceTime c| < delta / (1 + ouRetainedScale c) ↔
      |t - contractedBalanceTime c| * (1 + ouRetainedScale c) < delta)
  simpa [mul_comm] using h.symm

end

end VPSP.RadialTwistOUContractedBalanceTime

#print axioms VPSP.RadialTwistOUContractedBalanceTime.contractedIdentityCoefficient_balanceTime
#print axioms VPSP.RadialTwistOUContractedBalanceTime.eq_contractedBalanceTime_of_coefficient_eq
#print axioms VPSP.RadialTwistOUContractedBalanceTime.coefficient_sub_time_eq_balanceSlope_mul
#print axioms VPSP.RadialTwistOUContractedBalanceTime.abs_coefficient_sub_time_lt_iff
