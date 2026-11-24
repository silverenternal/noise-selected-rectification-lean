import Research.NoiseSelectedRectification.R7CriticalManuscriptCutoffAlignment20260924

/-!
# Critical manuscript escape-scale growth

The named manuscript scale diverges along any supplied nonnegative critical
root sequence.  This is a scale middleware atom only: no selected-root
existence, density limit, or total-variation identification is asserted.
-/
namespace VPSP.R7CriticalManuscriptEscapeScaleGrowth20260924

open Filter
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalRootGrowthAtom
open VPSP.R7CriticalManuscriptCutoffAlignment20260924
noncomputable section

/-- The named logarithmic manuscript escape scale tends to infinity along a
supplied nonnegative critical-root sequence at natural cutoffs. -/
theorem tendsto_criticalManuscriptEscapeScale_atTop
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ => criticalManuscriptEscapeScale (T n)) atTop atTop := by
  unfold criticalManuscriptEscapeScale
  apply Real.tendsto_log_atTop.comp
  exact Filter.tendsto_atTop_add_const_left atTop 1
    (tendsto_critical_roots_at_nat_cutoff T hT_nonneg hroot)

/-- The physical selected-candidate successor indexing preserves divergence of
its named manuscript escape scale. -/
theorem tendsto_criticalManuscriptEscapeScale_succ_atTop
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ => criticalManuscriptEscapeScale (T (n + 1))) atTop atTop := by
  exact (tendsto_criticalManuscriptEscapeScale_atTop T hT_nonneg hroot).comp
    (tendsto_add_atTop_nat 1)

end
end VPSP.R7CriticalManuscriptEscapeScaleGrowth20260924

#print axioms VPSP.R7CriticalManuscriptEscapeScaleGrowth20260924.tendsto_criticalManuscriptEscapeScale_atTop
#print axioms VPSP.R7CriticalManuscriptEscapeScaleGrowth20260924.tendsto_criticalManuscriptEscapeScale_succ_atTop
