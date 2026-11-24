import Research.NoiseSelectedRectification.R7LogTailCriticalSecondHalfAtom

/-!
# Critical scalar log-tail: complete finite-head loss bridge

This atom joins the root-free first-half domination and the uniformly bounded
second-half loss.  Its constant is deliberately left as the literal positive
ray integral of the already-integrable root-free kernel; no beta or gamma
value is asserted here.
-/

namespace VPSP.R7LogTailCriticalFullHeadAtom

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom
open VPSP.R7LogTailCriticalSecondHalfAtom

noncomputable section

/-- Literal root-free early-head mass used in the complete-head bound. -/
def criticalUniformHeadMass : ℝ :=
  ∫ t in Ioi (0 : ℝ), scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t)

/-- The finite initial segment of the root-free kernel is bounded by its
literal full positive-ray mass. -/
theorem criticalUniformHeadKernel_Ioc_setIntegral_le_mass {T : ℝ} :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t)) ≤
      criticalUniformHeadMass := by
  unfold criticalUniformHeadMass
  apply setIntegral_mono_set integrableOn_criticalUniformHeadKernel
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    unfold scalarEquation49Weight
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
      (Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) _)) (by linarith)
  · exact Filter.Eventually.of_forall fun t ht => ht.1

/-- The actual first-half loss is bounded by the same root-free full-ray
mass. -/
theorem criticalWeightedDeficit_firstHalf_setIntegral_le_mass {L T : ℝ}
    (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 (T / 2), criticalWeightedDeficit L t) ≤
      criticalUniformHeadMass :=
  (criticalWeightedDeficit_firstHalf_setIntegral_le_uniformKernel hT rootT).trans
    (criticalUniformHeadKernel_Ioc_setIntegral_le_mass (T := T / 2))

/-- The literal deficit is integrable over the whole finite critical head. -/
theorem integrableOn_criticalWeightedDeficit_fullHead {L T : ℝ} (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    IntegrableOn (criticalWeightedDeficit L) (Ioc 0 T) := by
  have hset : Ioc 0 (T / 2) ∪ Ioc (T / 2) T = Ioc 0 T :=
    Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have hint : IntegrableOn (criticalWeightedDeficit L)
      (Ioc 0 (T / 2) ∪ Ioc (T / 2) T) :=
    (integrableOn_union).2 ⟨
      integrableOn_criticalWeightedDeficit_firstHalf hT rootT,
      integrableOn_criticalWeightedDeficit_secondHalf hT rootT⟩
  simpa only [hset] using hint

/-- At physical cutoff `L ≥ 1`, the whole literal critical head loss is
bounded by the literal root-free mass plus one. -/
theorem criticalWeightedDeficit_fullHead_setIntegral_le_mass_add_one
    {L T : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 T, criticalWeightedDeficit L t) ≤
      criticalUniformHeadMass + 1 := by
  have hset : Ioc 0 (T / 2) ∪ Ioc (T / 2) T = Ioc 0 T :=
    Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have hsplit : (∫ t in Ioc 0 T, criticalWeightedDeficit L t) =
      (∫ t in Ioc 0 (T / 2), criticalWeightedDeficit L t) +
        ∫ t in Ioc (T / 2) T, criticalWeightedDeficit L t := by
    calc
      (∫ t in Ioc 0 T, criticalWeightedDeficit L t) =
          ∫ t in Ioc 0 (T / 2) ∪ Ioc (T / 2) T, criticalWeightedDeficit L t := by
        rw [hset]
      _ = _ := setIntegral_union (Ioc_disjoint_Ioc.mpr (by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)])) measurableSet_Ioc
        (integrableOn_criticalWeightedDeficit_firstHalf hT rootT)
        (integrableOn_criticalWeightedDeficit_secondHalf hT rootT)
  rw [hsplit]
  exact add_le_add
    (criticalWeightedDeficit_firstHalf_setIntegral_le_mass hT rootT)
    (criticalWeightedDeficit_secondHalf_setIntegral_le_one_of_one_le_L hL hT rootT)

end
end VPSP.R7LogTailCriticalFullHeadAtom

#print axioms VPSP.R7LogTailCriticalFullHeadAtom.criticalUniformHeadKernel_Ioc_setIntegral_le_mass
#print axioms VPSP.R7LogTailCriticalFullHeadAtom.criticalWeightedDeficit_firstHalf_setIntegral_le_mass
#print axioms VPSP.R7LogTailCriticalFullHeadAtom.integrableOn_criticalWeightedDeficit_fullHead
#print axioms VPSP.R7LogTailCriticalFullHeadAtom.criticalWeightedDeficit_fullHead_setIntegral_le_mass_add_one
