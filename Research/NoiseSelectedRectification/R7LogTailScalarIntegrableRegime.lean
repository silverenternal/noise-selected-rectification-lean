import Research.NoiseSelectedRectification.R7LogTailScalarEquation49Normalizer
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Scalar integrable regime for the R7 equation-(49) tail weight

For the literal scalar equation-(49) reduction, this module proves that the
un-cut weight `t^(-1/2) (1+t)^(-β)` is integrable on `(0,∞)` whenever
`1/2 < β`.  Hence every actual soft-cutoff factor valued in `[0,1]` is
integrably dominated.  It does not establish the manuscript's moving-cutoff
limit: that additionally needs pointwise convergence of its particular phase.
-/

namespace VPSP.R7LogTailScalarIntegrableRegime

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer

noncomputable section

/-- The scalar equation-(49) un-cut Mellin weight is integrable in the
integrable regime `1/2 < β`. -/
theorem integrableOn_scalarEquation49Weight {beta : ℝ} (hbeta : (1 : ℝ) / 2 < beta) :
    IntegrableOn (scalarEquation49Weight beta) (Ioi (0 : ℝ)) := by
  let f : ℝ → ℝ := scalarEquation49Weight beta
  have hlocal_base : IntegrableOn (fun t : ℝ => t ^ (-((1 : ℝ) / 2)) ) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hlocal : IntegrableOn f (Ioc 0 1) := by
    apply hlocal_base.mono'
    · change AEStronglyMeasurable
        ((fun t : ℝ => t ^ (-((1 : ℝ) / 2)) ) *
          fun t : ℝ => (1 + t) ^ (-beta)) (volume.restrict (Ioc 0 1))
      apply hlocal_base.aestronglyMeasurable.mul
      exact ((continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
        Or.inl (by change 1 + t ≠ 0; linarith [ht.1])).aestronglyMeasurable measurableSet_Ioc
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    have hone : 1 ≤ 1 + t := by linarith
    have hpos : 0 < 1 + t := by linarith
    have hp : 0 ≤ (1 + t) ^ (-beta) := by positivity
    have hle : (1 + t) ^ (-beta) ≤ 1 := by
      simpa using
        (Real.rpow_le_rpow_of_nonpos zero_lt_one hone (by linarith : -beta ≤ 0))
    simp only [f, scalarEquation49Weight, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ t ^ (-((1 : ℝ) / 2))), abs_of_nonneg hp]
    exact mul_le_of_le_one_right (by positivity) hle
  have htail_base : IntegrableOn (fun t : ℝ => t ^ (-((1 : ℝ) / 2) - beta)) (Ioi 1) := by
    apply integrableOn_Ioi_rpow_of_lt
    · linarith [hbeta]
    · norm_num
  have htail : IntegrableOn f (Ioi 1) := by
    apply htail_base.mono'
    · change AEStronglyMeasurable
        ((fun t : ℝ => t ^ (-((1 : ℝ) / 2)) ) *
          fun t : ℝ => (1 + t) ^ (-beta)) (volume.restrict (Ioi 1))
      exact
        ((continuousOn_id.rpow_const fun t ht =>
          Or.inl (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
          measurableSet_Ioi).mul
          (((continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
            Or.inl (by change 1 + t ≠ 0; linarith [Set.mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := ht.le
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hbase : 0 ≤ t ^ (-((1 : ℝ) / 2) : ℝ) := by positivity
    have hp : 0 ≤ t ^ (-beta) := by positivity
    have hle : (1 + t) ^ (-beta) ≤ t ^ (-beta) := by
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have hpow : t ^ (-((1 : ℝ) / 2) - beta) =
        t ^ (-((1 : ℝ) / 2)) * t ^ (-beta) := by
      simpa [sub_eq_add_neg] using (Real.rpow_add ht0 (-((1 : ℝ) / 2)) (-beta))
    simp only [f, scalarEquation49Weight, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg hbase, abs_of_nonneg (by positivity : 0 ≤ (1 + t) ^ (-beta)),
      hpow]
    exact mul_le_mul_of_nonneg_left hle hbase
  have hunion : IntegrableOn f (Ioc 0 1 ∪ Ioi 1) := hlocal.union htail
  have hsets : Ioc 0 1 ∪ Ioi 1 = Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · intro ht
      rcases ht with ht | ht
      · exact ht.1
      · exact lt_trans zero_lt_one ht
    · intro ht
      rcases lt_trichotomy t 1 with hlt | heq | hgt
      · exact Or.inl ⟨ht, hlt.le⟩
      · exact Or.inl ⟨by linarith [ht], heq.le⟩
      · exact Or.inr hgt
  rw [hsets] at hunion
  exact hunion

/-- Any scalar equation-(49) soft cutoff bounded in absolute value by one is
integrably dominated by the un-cut integrable-regime weight. -/
theorem integrableOn_scalarEquation49Weight_mul_of_abs_le_one
    {beta : ℝ} (hbeta : (1 : ℝ) / 2 < beta) (D : ℝ → ℝ)
    (hDmeas : AEStronglyMeasurable D (volume.restrict (Ioi (0 : ℝ))) )
    (hD : ∀ t : ℝ, |D t| ≤ 1) :
    IntegrableOn (fun t => scalarEquation49Weight beta t * D t) (Ioi (0 : ℝ)) := by
  apply (integrableOn_scalarEquation49Weight hbeta).mono'
  · apply (integrableOn_scalarEquation49Weight hbeta).aestronglyMeasurable.mul hDmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  have hw : 0 ≤ scalarEquation49Weight beta t := by
    unfold scalarEquation49Weight
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) _)
      (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht] : 0 ≤ 1 + t) _)
  rw [abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (hD t)

/-- Dominated-convergence bridge for scalar equation (49).  Once a concrete
sequence of soft cutoffs is measurable, pointwise convergent, and bounded by
one, its scalar normalizer integrals converge in the integrable regime.  This
is deliberately abstract: it does not assert that the active manuscript's
moving phase satisfies the supplied pointwise-limit hypothesis. -/
theorem tendsto_setIntegral_scalarEquation49Weight_mul_of_dominated
    {beta : ℝ} (hbeta : (1 : ℝ) / 2 < beta)
    (D : ℕ → ℝ → ℝ) (Dlimit : ℝ → ℝ)
    (hDmeas : ∀ n, AEStronglyMeasurable (D n) (volume.restrict (Ioi (0 : ℝ))))
    (hDbound : ∀ n t, |D n t| ≤ 1)
    (hDlimit : ∀ t, Filter.Tendsto (fun n => D n t) Filter.atTop (nhds (Dlimit t))) :
    Filter.Tendsto
      (fun n => ∫ t in Ioi (0 : ℝ), scalarEquation49Weight beta t * D n t)
      Filter.atTop
      (nhds (∫ t in Ioi (0 : ℝ), scalarEquation49Weight beta t * Dlimit t)) := by
  apply tendsto_integral_of_dominated_convergence (scalarEquation49Weight beta)
  · intro n
    exact (integrableOn_scalarEquation49Weight hbeta).aestronglyMeasurable.mul (hDmeas n)
  · exact integrableOn_scalarEquation49Weight hbeta
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hw : 0 ≤ scalarEquation49Weight beta t := by
      unfold scalarEquation49Weight
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) _)
        (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht] : 0 ≤ 1 + t) _)
    rw [abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw (hDbound n t)
  · filter_upwards [] with t
    exact (tendsto_const_nhds.mul (hDlimit t))

end

end VPSP.R7LogTailScalarIntegrableRegime

#print axioms VPSP.R7LogTailScalarIntegrableRegime.integrableOn_scalarEquation49Weight
#print axioms VPSP.R7LogTailScalarIntegrableRegime.integrableOn_scalarEquation49Weight_mul_of_abs_le_one
#print axioms VPSP.R7LogTailScalarIntegrableRegime.tendsto_setIntegral_scalarEquation49Weight_mul_of_dominated
