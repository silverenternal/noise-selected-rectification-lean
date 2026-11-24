import Research.NoiseSelectedRectification.R7CriticalMellinInitialSegmentAtom
import Research.NoiseSelectedRectification.R7CriticalMellinUpperAtom

namespace VPSP.R7CriticalMellinTruncationUpperAtom
open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalNormalizerHeadBridgeAtom
open VPSP.R7CriticalMellinInitialSegmentAtom
open VPSP.R7CriticalMellinUpperAtom
noncomputable section

theorem criticalMellinMass_le_two_add_log {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1:ℝ)/2) t) ≤ 2 + Real.log T := by
  have hw := integrableOn_criticalMellinWeight_Ioc (T:=T) (by linarith)
  have hsub : Ioc (1 : ℝ) T ⊆ Ioc 0 T := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hw1 : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 1 T) :=
    hw.mono_set hsub
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 T) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact continuousOn_inv₀.mono (fun t ht => ne_of_gt (by linarith [ht.1]))
  have htail : (∫ t in Ioc 1 T, scalarEquation49Weight ((1:ℝ)/2) t) ≤ Real.log T := by
    calc
      _ ≤ ∫ t in Ioc 1 T, t⁻¹ := by
        apply integral_mono_ae hw1 hi
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact criticalMellinWeight_le_inv (by linarith [ht.1])
      _ = Real.log T := by
        rw [← intervalIntegral.integral_of_le hT, integral_inv_of_pos (by norm_num) (by linarith)]
        norm_num
  have hsplit : Ioc 0 1 ∪ Ioc 1 T = Ioc 0 T := Ioc_union_Ioc_eq_Ioc (by norm_num) hT
  rw [← hsplit, setIntegral_union (Ioc_disjoint_Ioc.mpr (by simp)) measurableSet_Ioc
    (VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalMellinWeight_Ioc (by norm_num)) hw1]
  linarith [setIntegral_criticalMellinWeight_Ioc_zero_one_le_two]

/-- Literal Mellin-mass head decomposition: the critical Mellin mass on
`(0, T]` equals the head primitive mass on `(0, 1]` plus the truncation mass
on `(1, T]`. -/
theorem criticalMellinTruncationUpper_with_head_decomposition {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1:ℝ)/2) t) =
      (∫ t in Ioc 0 1, scalarEquation49Weight ((1:ℝ)/2) t) +
        (∫ t in Ioc 1 T, scalarEquation49Weight ((1:ℝ)/2) t) := by
  have hw := integrableOn_criticalMellinWeight_Ioc (T:=T) (by linarith)
  have hsub : Ioc (1 : ℝ) T ⊆ Ioc 0 T := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hw1 : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 1 T) :=
    hw.mono_set hsub
  have hsplit : Ioc 0 1 ∪ Ioc 1 T = Ioc 0 T := Ioc_union_Ioc_eq_Ioc (by norm_num) hT
  rw [← hsplit, setIntegral_union (Ioc_disjoint_Ioc.mpr (by simp)) measurableSet_Ioc
    (VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalMellinWeight_Ioc (by norm_num)) hw1]
end
end VPSP.R7CriticalMellinTruncationUpperAtom
#print axioms VPSP.R7CriticalMellinTruncationUpperAtom.criticalMellinMass_le_two_add_log
#print axioms VPSP.R7CriticalMellinTruncationUpperAtom.criticalMellinTruncationUpper_with_head_decomposition
