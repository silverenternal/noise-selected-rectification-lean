import Research.NoiseSelectedRectification.R7CriticalNormalizerLogBoundsAtom
import Research.NoiseSelectedRectification.R7CriticalMellinSharpLowerAtom
import Research.NoiseSelectedRectification.R7CriticalNormalizerMellinGapAtom
import Research.NoiseSelectedRectification.R7CriticalMellinLogWindowAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalLinearUpperAtom

namespace VPSP.R7CriticalNormalizerLogWindowAtom
open Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalNormalizerLogBoundsAtom
open VPSP.R7CriticalMellinSharpLowerAtom
open VPSP.R7CriticalNormalizerMellinGapAtom
open VPSP.R7CriticalMellinLogWindowAtom
open VPSP.R7LogTailCriticalRootGrowthAtom
open VPSP.R7LogTailCriticalLinearUpperAtom
noncomputable section
/-- A literal selected critical root has normalizer within a uniform bounded
window of its root logarithm. -/
theorem critical_normalizer_sub_log_mem_Icc
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) - Real.log T ∈ Icc (-2) 6 := by
  constructor
  · linarith [log_sub_two_le_critical_normalizer hT rootT]
  · linarith [critical_normalizer_log_upper hT rootT]

/-- Unified `(K - log(2L))` log-window statement combining the cutoff
normalizer window, the root-truncated critical Mellin mass window, and the
physical root-bracket `2L ≤ T ≤ 4L`.

Decomposition:

```
  K(L,1/2) - log(2L) =
    (K - M(T)) + (M(T) - log T) + (log T - log(2L))
```

where `M(T) = ∫_0^T scalarEquation49Weight (1/2) t dt`.  Each bracket is
controlled by a uniform interval:

- `(K - M(T)) ∈ Icc (-2) 4`         (cutoff-normalizer / Mellin gap),
- `(M(T) - log T) ∈ Icc 0 2`         (critical Mellin log-window),
- `(log T - log(2L)) ∈ Icc 0 (log 2)` (root bracket `2L ≤ T ≤ 4L`).

Summing gives `K(L,1/2) - log(2L) ∈ Icc (-2) (6 + log 2)`.  This is a
constant envelope independent of the `log(2L)` growth; the Mellin
log-window enters as the second term of the decomposition, isolating the
root-truncated critical Mellin mass deviation from `log T`. -/
theorem critical_normalizer_log_window_unified_with_mellin
    {L T : ℝ} (hL : 1 ≤ L) (hT : 2 ≤ T) (hT_nonneg : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) - Real.log (2 * L) ∈ Icc (-2) (6 + Real.log 2) := by
  have hT1 : 1 ≤ T := le_trans (by norm_num : (1 : ℝ) ≤ 2) hT
  -- Three uniform brackets.
  have hgap :
      scalarEquation49K L ((1 : ℝ) / 2) -
        (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ∈ Icc (-2) 4 :=
    critical_normalizer_sub_truncatedMellin_mem_Icc hT1 rootT
  have hmass :
      (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) - Real.log T ∈ Icc 0 2 :=
    criticalMellinMass_sub_log_mem_Icc hT1
  -- Root bracket: 2L ≤ T ≤ 4L.
  have hlower : 2 * L ≤ T := two_mul_L_le_of_critical_root hT_nonneg rootT
  have hupper : T ≤ 4 * L := critical_root_le_four_mul_L hL hT_nonneg rootT
  -- Positivity of L, 2L, T, and 4L.
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by norm_num) hL
  have h2Lpos : (0 : ℝ) < 2 * L := by positivity
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) hT1
  have h4Lpos : (0 : ℝ) < 4 * L := by positivity
  -- Logarithm inequalities from root bracket.
  have hlog_lower : Real.log (2 * L) ≤ Real.log T :=
    (Real.log_le_log_iff h2Lpos hTpos).mpr hlower
  have hlog_upper : Real.log T ≤ Real.log (4 * L) :=
    (Real.log_le_log_iff hTpos h4Lpos).mpr hupper
  -- log T - log(2L) ≤ log((4L)/(2L)) = log 2.
  have hT_div_2L_pos : (0 : ℝ) < T / (2 * L) := div_pos hTpos h2Lpos
  have hT_div_2L_le_two : T / (2 * L) ≤ 2 := by
    rw [div_le_iff₀ h2Lpos]
    linarith
  have hlog_T_minus_log_2L_le : Real.log T - Real.log (2 * L) ≤ Real.log 2 := by
    rw [← Real.log_div hTpos.ne' h2Lpos.ne']
    exact (Real.log_le_log_iff hT_div_2L_pos (by norm_num : (0 : ℝ) < 2)).mpr hT_div_2L_le_two
  have hlog_T_minus_log_2L_ge : Real.log T - Real.log (2 * L) ≥ 0 :=
    sub_nonneg.mpr hlog_lower
  -- Move the three interval pieces through linarith.
  constructor
  · have hgap_lo := hgap.1
    have hmass_lo := hmass.1
    have hK : scalarEquation49K L ((1 : ℝ) / 2) -
        Real.log (2 * L) =
        (scalarEquation49K L ((1 : ℝ) / 2) -
          (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t)) +
        ((∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) -
          Real.log T) +
        (Real.log T - Real.log (2 * L)) := by
      ring
    rw [hK]
    nlinarith
  · have hgap_hi := hgap.2
    have hmass_hi := hmass.2
    have hK : scalarEquation49K L ((1 : ℝ) / 2) -
        Real.log (2 * L) =
        (scalarEquation49K L ((1 : ℝ) / 2) -
          (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t)) +
        ((∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) -
          Real.log T) +
        (Real.log T - Real.log (2 * L)) := by
      ring
    rw [hK]
    linarith
end
end VPSP.R7CriticalNormalizerLogWindowAtom
#print axioms VPSP.R7CriticalNormalizerLogWindowAtom.critical_normalizer_sub_log_mem_Icc
#print axioms VPSP.R7CriticalNormalizerLogWindowAtom.critical_normalizer_log_window_unified_with_mellin
