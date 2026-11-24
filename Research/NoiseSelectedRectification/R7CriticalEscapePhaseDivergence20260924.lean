import Research.NoiseSelectedRectification.R7CriticalDsoftPhaseLimits20260924

/-!
# R7 critical escape phase divergence away from the unit interface

For any scale tending to infinity, this module proves the two deterministic
phase limits needed by the critical source density.  No root equation is
needed: the statement is intrinsic to `g(A r)-g(A)`.
-/

namespace VPSP.R7CriticalEscapePhaseDivergence20260924

open Filter Topology
open VPSP.R7CriticalEscapeHGAlgebra20260924
open VPSP.R7CriticalDsoftPhaseLimits20260924

noncomputable section

private theorem tendsto_linear_mul_exp_neg_atTop_zero
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (A : ι → ℝ) (hA : Tendsto A l atTop) (c : ℝ) :
    Tendsto (fun i => A i * c * Real.exp (-A i)) l (𝓝 0) := by
  have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (1 : ℝ) 1 one_pos).comp hA
  have hscaled := hbase.const_mul c
  simpa [Function.comp_def, Real.rpow_one, mul_assoc, mul_left_comm, mul_comm]
    using hscaled

/-- Below the unit escape coordinate, the literal `g`-difference tends to
negative infinity. -/
theorem tendsto_criticalEscapeG_mul_sub_atBot
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (A : ι → ℝ) (hA : Tendsto A l atTop) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun i => criticalEscapeG (A i * r) - criticalEscapeG (A i))
      l atBot := by
  let c : ℝ := 1 - r
  have hc : 0 < c := sub_pos.mpr hr1
  have hneg : Tendsto (fun i => -(A i * c)) l atBot := by
    exact Filter.tendsto_neg_atBot_iff.mpr (hA.atTop_mul_const hc)
  have hsmallExp : Tendsto (fun i => Real.exp (-(A i * c))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hsmallLin : Tendsto (fun i => A i * c * Real.exp (-A i)) l (𝓝 0) :=
    tendsto_linear_mul_exp_neg_atTop_zero A hA c
  have hbracket : Tendsto (fun i =>
      Real.exp (-(A i * c)) - 1 + A i * c * Real.exp (-A i)) l (𝓝 (-1)) := by
    convert (hsmallExp.sub tendsto_const_nhds).add hsmallLin using 1 <;> norm_num
  have hExpA : Tendsto (fun i => Real.exp (A i)) l atTop :=
    Real.tendsto_exp_atTop.comp hA
  have hprod := hExpA.atTop_mul_neg (by norm_num : (-1 : ℝ) < 0) hbracket
  apply hprod.congr'
  filter_upwards [] with i
  have hexp1 : Real.exp (A i) * Real.exp (-(A i * c)) =
      Real.exp (A i * r) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  have hexp2 : Real.exp (A i) * Real.exp (-A i) = 1 := by
    rw [← Real.exp_add]
    norm_num
  unfold criticalEscapeG
  rw [mul_add, mul_sub, hexp1]
  dsimp [c]
  have hlinear : Real.exp (A i) * (A i * (1 - r) * Real.exp (-A i)) =
      A i * (1 - r) := by
    calc
      Real.exp (A i) * (A i * (1 - r) * Real.exp (-A i)) =
          (A i * (1 - r)) * (Real.exp (A i) * Real.exp (-A i)) := by ring
      _ = A i * (1 - r) := by rw [hexp2, mul_one]
  rw [hlinear]
  ring

/-- Above the unit escape coordinate, the literal `g`-difference tends to
positive infinity. -/
theorem tendsto_criticalEscapeG_mul_sub_atTop
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (A : ι → ℝ) (hA : Tendsto A l atTop) {r : ℝ}
    (hr1 : 1 < r) :
    Tendsto (fun i => criticalEscapeG (A i * r) - criticalEscapeG (A i))
      l atTop := by
  let c : ℝ := r - 1
  have hc : 0 < c := sub_pos.mpr hr1
  have hneg : Tendsto (fun i => -(A i * c)) l atBot := by
    exact Filter.tendsto_neg_atBot_iff.mpr (hA.atTop_mul_const hc)
  have hsmallExp : Tendsto (fun i => Real.exp (-(A i * c))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hsmallLin : Tendsto (fun i => A i * c * Real.exp (-(r * A i))) l (𝓝 0) := by
    have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (1 : ℝ) r (lt_trans zero_lt_one hr1)).comp hA
    have hscaled := hbase.const_mul c
    simpa [Function.comp_def, Real.rpow_one, mul_assoc, mul_left_comm, mul_comm]
      using hscaled
  have hbracket : Tendsto (fun i =>
      1 - Real.exp (-(A i * c)) - A i * c * Real.exp (-(r * A i)))
      l (𝓝 1) := by
    convert (tendsto_const_nhds.sub hsmallExp).sub hsmallLin using 1 <;> norm_num
  have hExpAr : Tendsto (fun i => Real.exp (A i * r)) l atTop :=
    Real.tendsto_exp_atTop.comp (hA.atTop_mul_const (lt_trans zero_lt_one hr1))
  have hprod := hExpAr.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) hbracket
  apply hprod.congr'
  filter_upwards [] with i
  have hexp1 : Real.exp (A i * r) * Real.exp (-(A i * c)) =
      Real.exp (A i) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  have hexp2 : Real.exp (A i * r) * Real.exp (-(r * A i)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    norm_num
  unfold criticalEscapeG
  rw [mul_sub, mul_sub, hexp1]
  dsimp [c]
  have hlinear : Real.exp (A i * r) *
      (A i * (r - 1) * Real.exp (-(r * A i))) = A i * (r - 1) := by
    calc
      Real.exp (A i * r) * (A i * (r - 1) * Real.exp (-(r * A i))) =
          (A i * (r - 1)) *
            (Real.exp (A i * r) * Real.exp (-(r * A i))) := by ring
      _ = A i * (r - 1) := by rw [hexp2, mul_one]
  rw [hlinear]
  ring

/-- The corresponding soft-cutoff limit below the unit interface. -/
theorem tendsto_criticalEscapeDsoft_phase_one
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (A : ι → ℝ) (hA : Tendsto A l atTop) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun i => criticalEscapeDsoft
      (criticalEscapeG (A i * r) - criticalEscapeG (A i))) l (𝓝 1) :=
  tendsto_criticalEscapeDsoft_one_of_tendsto_atBot
    (tendsto_criticalEscapeG_mul_sub_atBot A hA hr0 hr1)

/-- The corresponding soft-cutoff limit above the unit interface. -/
theorem tendsto_criticalEscapeDsoft_phase_zero
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (A : ι → ℝ) (hA : Tendsto A l atTop) {r : ℝ}
    (hr1 : 1 < r) :
    Tendsto (fun i => criticalEscapeDsoft
      (criticalEscapeG (A i * r) - criticalEscapeG (A i))) l (𝓝 0) :=
  tendsto_criticalEscapeDsoft_zero_of_tendsto_atTop
    (tendsto_criticalEscapeG_mul_sub_atTop A hA hr1)

end
end VPSP.R7CriticalEscapePhaseDivergence20260924

#print axioms VPSP.R7CriticalEscapePhaseDivergence20260924.tendsto_criticalEscapeG_mul_sub_atBot
#print axioms VPSP.R7CriticalEscapePhaseDivergence20260924.tendsto_criticalEscapeG_mul_sub_atTop
#print axioms VPSP.R7CriticalEscapePhaseDivergence20260924.tendsto_criticalEscapeDsoft_phase_one
#print axioms VPSP.R7CriticalEscapePhaseDivergence20260924.tendsto_criticalEscapeDsoft_phase_zero
