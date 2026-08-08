import Research.NoiseSelectedRectification.RadialTwistOUContractedMap

/-!
# First-order OU contraction

This file identifies the deterministic first-order displacement introduced by
the retained OU source coordinate.  It is an input to a future refresh
generator calculation, not the derivative of the rectification endpoint: the
posterior quotient and its characteristic still contribute separate terms.
-/

namespace VPSP.OUContractionFirstOrder

open Filter Set Topology
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistCoreJacobian

noncomputable section

/-- Secant of the retained OU scale at zero refresh. -/
def retainedScaleSecant (c : ℝ) : ℝ := (ouRetainedScale c - 1) / c

/-- Exact rationalized form of the retained-scale secant. -/
theorem retainedScaleSecant_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    retainedScaleSecant c = -(1 + Real.sqrt (1 - c))⁻¹ := by
  have hsqrtSq : (Real.sqrt (1 - c)) ^ 2 = 1 - c :=
    Real.sq_sqrt (by linarith)
  have hden : 1 + Real.sqrt (1 - c) ≠ 0 := by positivity
  unfold retainedScaleSecant ouRetainedScale
  field_simp [ne_of_gt hc, hden]
  nlinarith

/-- The retained OU scale has right derivative `-1/2` at zero refresh. -/
theorem retainedScaleSecant_tendsto :
    Tendsto retainedScaleSecant (𝓝[>] (0 : ℝ)) (nhds (-1 / 2 : ℝ)) := by
  have hformula : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      retainedScaleSecant c = -(1 + Real.sqrt (1 - c))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono inf_le_left]
      with c hc hc1
    exact retainedScaleSecant_eq hc hc1
  have hid : Tendsto (fun c : ℝ => c) (𝓝[>] (0 : ℝ)) (nhds 0) :=
    tendsto_id.mono_left inf_le_left
  have hinner : Tendsto (fun c : ℝ => 1 - c)
      (𝓝[>] (0 : ℝ)) (nhds 1) := by
    simpa using tendsto_const_nhds.sub hid
  have hsqrt : Tendsto (fun c : ℝ => Real.sqrt (1 - c))
      (𝓝[>] (0 : ℝ)) (nhds 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hinner
  have hright : Tendsto (fun c : ℝ => -(1 + Real.sqrt (1 - c))⁻¹)
      (𝓝[>] (0 : ℝ)) (nhds (-1 / 2 : ℝ)) := by
    convert (tendsto_const_nhds.add hsqrt).inv₀
      (by norm_num : (1 : ℝ) + 1 ≠ 0) |>.neg using 1
    norm_num
  apply hright.congr'
  filter_upwards [hformula] with c hc
  exact hc.symm

/-- Refresh secant of the deterministic contracted centre. -/
def contractedCentreRefreshSecant
    (κ c t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  c⁻¹ • (ouContractedInterpolation κ c t x - straightInterpolation κ t x)

/-- Exact reduction of the centre secant to the retained scalar secant. -/
theorem contractedCentreRefreshSecant_eq
    {c : ℝ} (hc : c ≠ 0) (κ t : ℝ) (x : ℝ × ℝ) :
    contractedCentreRefreshSecant κ c t x =
      ((1 - t) * retainedScaleSecant c) • x := by
  unfold contractedCentreRefreshSecant
  rw [ouContractedInterpolation_sub_straightInterpolation]
  unfold retainedScaleSecant
  rw [smul_smul]
  congr 1
  field_simp

/-- The deterministic contracted centre contributes the first-order refresh
velocity `-(1-t)x/2`. -/
theorem contractedCentreRefreshSecant_tendsto
    (κ t : ℝ) (x : ℝ × ℝ) :
    Tendsto (fun c => contractedCentreRefreshSecant κ c t x)
      (𝓝[>] (0 : ℝ)) (nhds ((-(1 - t) / 2) • x)) := by
  have hs := retainedScaleSecant_tendsto.const_mul (1 - t)
  have hv := hs.smul_const x
  have hv' : Tendsto (fun c => ((1 - t) * retainedScaleSecant c) • x)
      (𝓝[>] (0 : ℝ)) (nhds ((-(1 - t) / 2) • x)) := by
    simpa [show (1 - t) * (-1 / 2 : ℝ) = -(1 - t) / 2 by ring] using hv
  apply hv'.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  symm
  rw [contractedCentreRefreshSecant_eq (ne_of_gt hc)]

end

end VPSP.OUContractionFirstOrder

#print axioms VPSP.OUContractionFirstOrder.retainedScaleSecant_eq
#print axioms VPSP.OUContractionFirstOrder.retainedScaleSecant_tendsto
#print axioms VPSP.OUContractionFirstOrder.contractedCentreRefreshSecant_tendsto
