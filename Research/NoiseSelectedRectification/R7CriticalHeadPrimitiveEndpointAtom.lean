import Research.NoiseSelectedRectification.R7CriticalHeadPrimitiveIntervalIntegralAtom
import Research.NoiseSelectedRectification.R7LogTailScalarEquation49Normalizer

/-!
# Critical scalar log-tail: primitive right-endpoint limit

This module establishes only the right-hand endpoint limit of the finite-head
primitive.  It makes no assertion about an improper integral.
-/

namespace VPSP.R7CriticalHeadPrimitiveEndpointAtom

open Filter
open MeasureTheory
open Topology
open Set
open VPSP.R7CriticalHeadPrimitiveDerivativeAtom
open VPSP.R7LogTailScalarEquation49Normalizer

noncomputable section

/-- For every fixed root parameter, the critical head primitive vanishes at
its positive zero endpoint. -/
theorem tendsto_criticalHeadPrimitive_nhdsGT_zero (T : ℝ) :
    Tendsto (criticalHeadPrimitive T) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hsub : Tendsto (fun t : ℝ => t - T) (𝓝[>] (0 : ℝ)) (𝓝 (0 - T)) :=
    hid.sub tendsto_const_nhds
  have hexp : Tendsto (fun t : ℝ => Real.exp (t - T))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (0 - T))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hsub
  have hsqrt : Tendsto (fun t : ℝ => Real.sqrt t)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hid
  have hadd : Tendsto (fun t : ℝ => 1 + t)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hid
  have hsqrt_one : Tendsto (fun t : ℝ => Real.sqrt (1 + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (1 + 0))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hadd
  have hden : Tendsto (fun t : ℝ => (Real.sqrt (1 + t)) ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.sqrt (1 + 0)) ^ 3)) := hsqrt_one.pow 3
  have hnum : Tendsto (fun t : ℝ =>
      Real.exp (t - T) * (1 + T) * Real.sqrt t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.exp (0 - T) * (1 + T)) * Real.sqrt 0)) :=
    (hexp.mul_const (1 + T)).mul hsqrt
  have hquot := hnum.div hden (by norm_num : (Real.sqrt (1 + 0)) ^ 3 ≠ 0)
  have hfun :
      ((fun t : ℝ => Real.exp (t - T) * (1 + T) * Real.sqrt t) /
        fun t : ℝ => (Real.sqrt (1 + t)) ^ 3) =
      (fun t : ℝ => Real.exp (t - T) * (1 + T) * Real.sqrt t /
        (Real.sqrt (1 + t)) ^ 3) := by
    ext t
    rfl
  rw [hfun] at hquot
  change Tendsto (fun t : ℝ =>
    Real.exp (t - T) * (1 + T) * Real.sqrt t /
      (Real.sqrt (1 + t)) ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0)
  simpa using hquot

/-- Sharper bridge: the right-hand endpoint value `criticalHeadPrimitive T 0`
is dominated by the initial segment mass
`∫ t in Ioc 0 1, scalarEquation49Weight (1/2) t`.  This combines the
endpoint limit from this atom with the explicit mass bound from
`R7CriticalMellinInitialSegmentAtom`. -/
theorem criticalHeadPrimitive_endpoint_le_initialSegmentMass (T : ℝ) :
    criticalHeadPrimitive T 0 ≤
      ∫ t in Ioc (0 : ℝ) 1, scalarEquation49Weight ((1 : ℝ) / 2) t := by
  have hend : criticalHeadPrimitive T 0 = 0 := by
    unfold criticalHeadPrimitive
    simp
  have hmass : (0 : ℝ) ≤
      ∫ t in Ioc (0 : ℝ) 1, scalarEquation49Weight ((1 : ℝ) / 2) t :=
    setIntegral_nonneg measurableSet_Ioc (fun t ht => by
      have htpos : 0 < t := ht.1
      unfold scalarEquation49Weight
      positivity)
  rw [hend]
  exact hmass

end
end VPSP.R7CriticalHeadPrimitiveEndpointAtom

#print axioms VPSP.R7CriticalHeadPrimitiveEndpointAtom.tendsto_criticalHeadPrimitive_nhdsGT_zero
#print axioms VPSP.R7CriticalHeadPrimitiveEndpointAtom.criticalHeadPrimitive_endpoint_le_initialSegmentMass
