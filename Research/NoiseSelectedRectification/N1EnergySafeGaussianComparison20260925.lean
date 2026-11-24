import Research.NoiseSelectedRectification.P2NSRSFibreSkeleton

/-!
# Energy-safe Gaussian comparison

The earlier finite-noise multiplier bound compared two Gaussian weights by
throwing away the lower energy completely, producing the non-uniform factor
`exp ((‖x‖ + rho)^2 / 2)`.  On an energy-adapted physical ball one can retain
the difference of the two squared norms.  The resulting factor is the
universal constant `exp 2`.
-/

namespace VPSP.N1EnergySafeGaussianComparison20260925

open Set Metric
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- Two points in a ball of radius `eta`, with
`eta * (‖x‖ + 1) ≤ 1`, have squared energies differing by at most four. -/
theorem sq_norm_sub_sq_norm_le_four_of_energySafeBall
    {d : ℕ} (x z z0 : NSRSAmbient d) {eta : ℝ}
    (heta : 0 ≤ eta) (heta_one : eta ≤ 1)
    (henergy : eta * (‖x‖ + 1) ≤ 1)
    (hz : z ∈ closedBall x eta) (hz0 : z0 ∈ closedBall x eta) :
    ‖z0‖ ^ 2 - ‖z‖ ^ 2 ≤ 4 := by
  have hzx : dist z x ≤ eta := by simpa [dist_comm] using (mem_closedBall.mp hz)
  have hz0x : dist z0 x ≤ eta := by simpa [dist_comm] using (mem_closedBall.mp hz0)
  have hnz : ‖z‖ ≤ ‖x‖ + eta := by
    calc
      ‖z‖ ≤ ‖x‖ + ‖x - z‖ := norm_le_norm_add_norm_sub x z
      _ = ‖x‖ + dist z x := by rw [dist_eq_norm, norm_sub_rev]
      _ ≤ ‖x‖ + eta := by linarith
  have hnz0 : ‖z0‖ ≤ ‖x‖ + eta := by
    calc
      ‖z0‖ ≤ ‖x‖ + ‖x - z0‖ := norm_le_norm_add_norm_sub x z0
      _ = ‖x‖ + dist z0 x := by rw [dist_eq_norm, norm_sub_rev]
      _ ≤ ‖x‖ + eta := by linarith
  have hdist : dist z0 z ≤ 2 * eta := by
    calc
      dist z0 z ≤ dist z0 x + dist x z := dist_triangle z0 x z
      _ ≤ eta + eta := by
        gcongr
        simpa [dist_comm] using hzx
      _ = 2 * eta := by ring
  have hnormdiff : |‖z0‖ - ‖z‖| ≤ 2 * eta := by
    calc
      |‖z0‖ - ‖z‖| ≤ ‖z0 - z‖ := abs_norm_sub_norm_le z0 z
      _ = dist z0 z := by rw [dist_eq_norm]
      _ ≤ 2 * eta := hdist
  have hdiff : ‖z0‖ - ‖z‖ ≤ 2 * eta :=
    (le_abs_self (‖z0‖ - ‖z‖)).trans hnormdiff
  have hsum : ‖z0‖ + ‖z‖ ≤ 2 * (‖x‖ + eta) := by linarith
  have heta_scaled : eta * (‖x‖ + eta) ≤ 1 := by
    have hxnonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hsum_nonneg : 0 ≤ ‖z0‖ + ‖z‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖z0‖ ^ 2 - ‖z‖ ^ 2 = (‖z0‖ - ‖z‖) * (‖z0‖ + ‖z‖) := by ring
    _ ≤ (2 * eta) * (‖z0‖ + ‖z‖) := by gcongr
    _ ≤ (2 * eta) * (2 * (‖x‖ + eta)) := by gcongr
    _ ≤ 4 := by nlinarith

/-- Energy-adapted balls give a centre-independent Gaussian ratio. -/
theorem gaussianWeight_le_exp_two_mul_of_energySafeBall
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x z z0 : NSRSAmbient d) {eta : ℝ}
    (heta : 0 ≤ eta) (heta_one : eta ≤ 1)
    (henergy : eta * (‖x‖ + 1) ≤ 1)
    (hz : z ∈ closedBall x eta) (hz0 : z0 ∈ closedBall x eta) :
    data.gaussianWeight z ≤ Real.exp 2 * data.gaussianWeight z0 := by
  have hsquare := sq_norm_sub_sq_norm_le_four_of_energySafeBall
    x z z0 heta heta_one henergy hz hz0
  unfold NSRSFibreSkeleton.gaussianWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

end

end VPSP.N1EnergySafeGaussianComparison20260925

#print axioms VPSP.N1EnergySafeGaussianComparison20260925.sq_norm_sub_sq_norm_le_four_of_energySafeBall
#print axioms VPSP.N1EnergySafeGaussianComparison20260925.gaussianWeight_le_exp_two_mul_of_energySafeBall
