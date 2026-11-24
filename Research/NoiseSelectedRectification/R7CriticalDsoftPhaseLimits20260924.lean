import Research.NoiseSelectedRectification.R7CriticalEscapeHGAlgebra20260924

/-!
# R7 soft-cutoff limits from phase divergence

This atom isolates the outer analytic map in the critical source density.
After it, the uniform-limit proof only has to establish the sign of the
literal phase divergence on either side of `r=1`.
-/

namespace VPSP.R7CriticalDsoftPhaseLimits20260924

open Filter Topology
open VPSP.R7CriticalEscapeHGAlgebra20260924

noncomputable section

/-- A phase tending to negative infinity makes the critical soft cutoff tend
to one. -/
theorem tendsto_criticalEscapeDsoft_one_of_tendsto_atBot
    {ι : Type*} {l : Filter ι} [l.NeBot] {phase : ι → ℝ}
    (hphase : Tendsto phase l atBot) :
    Tendsto (fun i => criticalEscapeDsoft (phase i)) l (𝓝 1) := by
  have hexp : Tendsto (fun i => Real.exp (phase i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hphase
  have hbase : Tendsto (fun i => 1 + Real.exp (phase i)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexp
  unfold criticalEscapeDsoft
  have hp := (Real.continuousAt_rpow_const (1 : ℝ) (-((1 : ℝ) / 2))
    (Or.inl one_ne_zero)).tendsto.comp hbase
  norm_num at hp ⊢
  exact hp

/-- A phase tending to positive infinity makes the critical soft cutoff tend
to zero. -/
theorem tendsto_criticalEscapeDsoft_zero_of_tendsto_atTop
    {ι : Type*} {l : Filter ι} [l.NeBot] {phase : ι → ℝ}
    (hphase : Tendsto phase l atTop) :
    Tendsto (fun i => criticalEscapeDsoft (phase i)) l (𝓝 0) := by
  have hexp : Tendsto (fun i => Real.exp (phase i)) l atTop :=
    Real.tendsto_exp_atTop.comp hphase
  have hbase : Tendsto (fun i => 1 + Real.exp (phase i)) l atTop :=
    Filter.tendsto_atTop_add_const_left l 1 hexp
  unfold criticalEscapeDsoft
  have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ) / 2)).comp hbase
  apply h.congr'
  filter_upwards [] with i
  rfl

end
end VPSP.R7CriticalDsoftPhaseLimits20260924

#print axioms VPSP.R7CriticalDsoftPhaseLimits20260924.tendsto_criticalEscapeDsoft_one_of_tendsto_atBot
#print axioms VPSP.R7CriticalDsoftPhaseLimits20260924.tendsto_criticalEscapeDsoft_zero_of_tendsto_atTop
