import Research.NoiseSelectedRectification.GaussianFirstMomentAnnulus

/-!
# A terminal two-scale schedule

The core posterior proof needs a radius that diverges in the rescaled source
coordinate while its physical radius still shrinks.  The explicit choice

`R(epsilon) = 1 / sqrt(epsilon)`

has `R(epsilon) -> infinity` and `epsilon * R(epsilon) -> 0` as
`epsilon -> 0+`.  This file proves those two facts separately from the radial
model and composes the first with the planar Gaussian first-moment tail.
-/

namespace VPSP.TerminalTwoScaleSchedule

open Filter Topology Set
open VPSP.GaussianFirstMomentAnnulus

noncomputable section

def terminalTwoScaleRadius (ε : ℝ) : ℝ := (Real.sqrt ε)⁻¹

theorem terminalTwoScaleRadius_pos {ε : ℝ} (hε : 0 < ε) :
    0 < terminalTwoScaleRadius ε := by
  exact inv_pos.mpr (Real.sqrt_pos.2 hε)

theorem gap_mul_terminalTwoScaleRadius {ε : ℝ} (hε : 0 < ε) :
    ε * terminalTwoScaleRadius ε = Real.sqrt ε := by
  have hs : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hε)
  unfold terminalTwoScaleRadius
  calc
    ε * (Real.sqrt ε)⁻¹ =
        (Real.sqrt ε * Real.sqrt ε) * (Real.sqrt ε)⁻¹ := by
      rw [Real.mul_self_sqrt hε.le]
    _ = Real.sqrt ε := by field_simp

private theorem tendsto_sqrt_nhdsGT_zero :
    Tendsto (fun ε : ℝ => Real.sqrt ε)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhdsWithin (0 : ℝ) (Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hwithin : ContinuousWithinAt (fun ε : ℝ => Real.sqrt ε)
        (Ioi 0) 0 := Real.continuous_sqrt.continuousAt.continuousWithinAt
    simpa using hwithin.tendsto
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Real.sqrt_pos.2 hε

theorem terminalTwoScaleRadius_tendsto_atTop :
    Tendsto terminalTwoScaleRadius
      (nhdsWithin (0 : ℝ) (Ioi 0)) atTop := by
  exact tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT_zero

theorem gap_mul_terminalTwoScaleRadius_tendsto_zero :
    Tendsto (fun ε : ℝ => ε * terminalTwoScaleRadius ε)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ε)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) :=
    tendsto_sqrt_nhdsGT_zero.mono_right inf_le_left
  apply hsqrt.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (gap_mul_terminalTwoScaleRadius hε).symm

theorem eventually_gap_mul_radius_lt {S : ℝ} (hS : 0 < S) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      ε * terminalTwoScaleRadius ε < S :=
  gap_mul_terminalTwoScaleRadius_tendsto_zero.eventually (Iio_mem_nhds hS)

/-- Every fixed positive-exponent first-moment Gaussian annulus vanishes
along the two-scale radius. -/
theorem planarGaussianFirstMomentTail_twoScale_tendsto_zero
    {a A B : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Tendsto
      (fun ε : ℝ => planarGaussianFirstMomentTail a A B
        (terminalTwoScaleRadius ε))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) :=
  (planarGaussianFirstMomentTail_tendsto_zero ha hA hB).comp
    terminalTwoScaleRadius_tendsto_atTop

end

end VPSP.TerminalTwoScaleSchedule

#print axioms VPSP.TerminalTwoScaleSchedule.terminalTwoScaleRadius_tendsto_atTop
#print axioms VPSP.TerminalTwoScaleSchedule.gap_mul_terminalTwoScaleRadius_tendsto_zero
#print axioms VPSP.TerminalTwoScaleSchedule.planarGaussianFirstMomentTail_twoScale_tendsto_zero
