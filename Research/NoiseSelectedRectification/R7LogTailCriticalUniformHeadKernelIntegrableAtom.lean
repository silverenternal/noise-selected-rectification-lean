import Research.NoiseSelectedRectification.R7LogTailCriticalUniformHeadKernelAtom
import Research.NoiseSelectedRectification.R7LogTailScalarIntegrableRegime
import Research.NoiseSelectedRectification.R7LogTailCriticalTruncatedHeadEstimate

/-!
# Critical scalar log-tail: root-free early-head kernel integrability

The root-free early-head kernel is precisely the equation-(49) Mellin weight
at exponent `3/2` on `(0,∞)`.  It is therefore integrable there by the already
formalized supercritical Mellin criterion.  This is a domination atom only;
it does not integrate the literal critical loss or address the second half of
the moving head.
-/

namespace VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarIntegrableRegime
open VPSP.R7LogTailCriticalUniformHeadKernelAtom

noncomputable section

/-- The root-free early-head kernel is integrable on the full positive ray. -/
theorem integrableOn_criticalUniformHeadKernel :
    IntegrableOn (fun t : ℝ => scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t))
      (Ioi (0 : ℝ)) := by
  have hbase := integrableOn_scalarEquation49Weight (beta := (3 : ℝ) / 2) (by norm_num)
  apply hbase.mono'
  · change AEStronglyMeasurable
      (fun t : ℝ => (t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2))) / (1 + t))
      (volume.restrict (Ioi 0))
    exact
      (((continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)).mul
          ((continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
            Or.inl (by
              change 1 + t ≠ 0
              have ht' : 0 < t := ht
              linarith))).div
          (continuousOn_const.add continuousOn_id)
          (fun t ht => by
            change 1 + t ≠ 0
            have ht' : 0 < t := ht
            linarith)).aestronglyMeasurable measurableSet_Ioi

  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have h1 : 0 < 1 + t := by linarith
  have hpow : (1 + t) ^ (-((1 : ℝ) / 2)) / (1 + t) =
      (1 + t) ^ (-((3 : ℝ) / 2)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h1]
    congr 1
    ring
  have hk : t ^ (-((1 : ℝ) / 2) : ℝ) * (1 + t) ^ (-((1 : ℝ) / 2)) / (1 + t) =
      t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((3 : ℝ) / 2)) := by
    calc
      t ^ (-((1 : ℝ) / 2) : ℝ) * (1 + t) ^ (-((1 : ℝ) / 2)) / (1 + t) =
          t ^ (-((1 : ℝ) / 2)) * ((1 + t) ^ (-((1 : ℝ) / 2)) / (1 + t)) := by ring
      _ = _ := by rw [hpow]
  simp only [scalarEquation49Weight, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤
    t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) / (1 + t))]
  exact hk.le

/-- Every initial positive interval inherits integrability of the root-free
critical early-head kernel. -/
theorem integrableOn_criticalUniformHeadKernel_Ioc {T : ℝ} :
    IntegrableOn (fun t : ℝ => scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t))
      (Ioc 0 T) := by
  apply (integrableOn_criticalUniformHeadKernel).mono_set
  intro t ht
  exact ht.1


/-- Literal critical weighted cutoff deficit, named locally to bridge the
root-free first-half domination to an actual set-integral statement. -/
def criticalWeightedDeficit (L : ℝ) (t : ℝ) : ℝ :=
  scalarEquation49Weight ((1 : ℝ) / 2) t *
    (1 - scalarEquation49SoftCutoff
      (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
        ((1 : ℝ) / 2) (Real.sqrt t)))

/-- The literal weighted deficit is integrable on the first half of every
nonnegative critical root head. -/
theorem integrableOn_criticalWeightedDeficit_firstHalf {L T : ℝ} (hT : 0 ≤ T)
    (rootT : VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 L
      ((1 : ℝ) / 2) T = 0) :
    IntegrableOn (criticalWeightedDeficit L) (Ioc 0 (T / 2)) := by
  apply (VPSP.R7LogTailCriticalTruncatedHeadEstimate.integrableOn_criticalHeadLoss hT rootT).mono_set
  intro t ht
  exact ⟨ht.1, le_trans ht.2 (by linarith)⟩

/-- On the first half of a nonnegative critical root head, the literal loss
integral is bounded by the corresponding integral of the root-free kernel. -/
theorem criticalWeightedDeficit_firstHalf_setIntegral_le_uniformKernel {L T : ℝ}
    (hT : 0 ≤ T)
    (rootT : VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 L
      ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 (T / 2), criticalWeightedDeficit L t) ≤
      ∫ t in Ioc 0 (T / 2), scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t) := by
  apply integral_mono_ae
    (integrableOn_criticalWeightedDeficit_firstHalf hT rootT)
    (integrableOn_criticalUniformHeadKernel_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact critical_root_weighted_head_deficit_le_uniform_kernel hT ht.1.le ht.2 rootT

end
end VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom

#print axioms VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom.integrableOn_criticalUniformHeadKernel
#print axioms VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom.integrableOn_criticalUniformHeadKernel_Ioc
#print axioms VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom.integrableOn_criticalWeightedDeficit_firstHalf
#print axioms VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom.criticalWeightedDeficit_firstHalf_setIntegral_le_uniformKernel
