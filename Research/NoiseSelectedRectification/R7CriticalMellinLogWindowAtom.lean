import Research.NoiseSelectedRectification.R7CriticalMellinSharpLowerAtom
import Research.NoiseSelectedRectification.R7CriticalNormalizerLogBoundsAtom
import Research.NoiseSelectedRectification.R7CriticalMellinExactConstantAtom
namespace VPSP.R7CriticalMellinLogWindowAtom
open MeasureTheory Set Filter
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalMellinSharpLowerAtom
open VPSP.R7CriticalNormalizerLogBoundsAtom
open VPSP.R7CriticalMellinExactConstantAtom
noncomputable section
/-- The root-truncated critical Mellin mass differs from `log T` by a
uniform amount on the large-root regime. -/
theorem criticalMellinMass_sub_log_mem_Icc {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1:ℝ)/2) t) - Real.log T ∈ Icc 0 2 := by
  constructor
  · linarith [log_le_criticalMellinMass hT]
  · linarith [criticalMellinMass_le_two_add_log hT]

/-- For large `T`, the root-truncated critical Mellin mass approximates
`log T + log 4` to within any prescribed positive tolerance `ε`. This
sharpens the coarse `0 ≤ M(T) - log T ≤ 2` window using the exact
limiting constant `log 4` produced by `R7CriticalMellinExactConstantAtom`. -/
theorem criticalMellinLogWindow_tight_at_large_T
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ t in Ioc 0 T, scalarEquation49Weight ((1:ℝ)/2) t)
          - Real.log T - Real.log 4| < ε := by
  have hlim :
      Tendsto (fun T : ℝ =>
        (∫ t in Ioc 0 T, scalarEquation49Weight ((1:ℝ)/2) t) - Real.log T)
        atTop (nhds (Real.log 4)) :=
    tendsto_criticalMellinMass_sub_log_atTop_eq_log_four
  have hball : ∀ᶠ T in atTop,
      |(∫ t in Ioc 0 T, scalarEquation49Weight ((1:ℝ)/2) t)
          - Real.log T - Real.log 4| < ε :=
    (hlim.eventually (Metric.ball_mem_nhds (Real.log 4) hε))
  obtain ⟨T₀, hT₀⟩ := (eventually_atTop.1 hball)
  exact ⟨T₀, fun T hT => hT₀ T hT⟩
end
end VPSP.R7CriticalMellinLogWindowAtom
#print axioms VPSP.R7CriticalMellinLogWindowAtom.criticalMellinMass_sub_log_mem_Icc
#print axioms VPSP.R7CriticalMellinLogWindowAtom.criticalMellinLogWindow_tight_at_large_T
