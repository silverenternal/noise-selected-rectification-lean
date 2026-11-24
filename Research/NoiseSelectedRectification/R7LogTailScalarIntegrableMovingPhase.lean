import Research.NoiseSelectedRectification.R7LogTailScalarIntegrableRegime

/-!
# Moving equation-(49) cutoff in the scalar integrable regime

For every fixed positive square coordinate `t`, this module proves that the
literal equation-(49) soft cutoff with `L = n` tends to one.  It also supplies
measurability and the `[0,1]` bound needed to instantiate the existing
integrable-regime dominated-convergence theorem.  The result is only the
scalar `d = 1, A = 1` moving-cutoff integral bridge; it does not evaluate the
limiting beta integral or establish the full manuscript asymptotics.
-/

namespace VPSP.R7LogTailScalarIntegrableMovingPhase

open MeasureTheory Set Filter
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarIntegrableRegime
open VPSP.R7LogTailScalarPhaseFactorization

noncomputable section

/-- The literal scalar equation-(49) cutoff along the concrete sequence
`L_n = n`. -/
def scalarEquation49MovingCutoff (beta : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  scalarEquation49SoftCutoff
    (scalarLogTailPhase (n : ℝ) beta (Real.sqrt t))

/-- At each fixed positive square coordinate, the actual scalar phase tends to
negative infinity along `L_n = n`. -/
theorem tendsto_scalarLogTailPhase_nat_atBot (beta : ℝ) {t : ℝ} :
    Tendsto (fun n : ℕ => scalarLogTailPhase (n : ℝ) beta (Real.sqrt t)) atTop atBot := by
  apply Filter.tendsto_atBot.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge
    ((Real.sqrt t ^ 2 - 2 * beta * Real.log (1 + Real.sqrt t ^ 2) - b) / 2 : ℝ)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  unfold scalarLogTailPhase
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- The actual scalar moving cutoff tends pointwise to one on the physical
square-coordinate domain. -/
theorem tendsto_scalarEquation49MovingCutoff_nat (beta : ℝ) {t : ℝ} :
    Tendsto (fun n : ℕ => scalarEquation49MovingCutoff beta n t) atTop (nhds 1) := by
  have hphase := tendsto_scalarLogTailPhase_nat_atBot beta (t := t)
  have hexp : Tendsto
      (fun n : ℕ => Real.exp (scalarLogTailPhase (n : ℝ) beta (Real.sqrt t)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hphase
  have hcont : ContinuousAt (fun u : ℝ => (1 + u) ^ (-((1 : ℝ) / 2))) 0 := by
    exact (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
  have hcut := hcont.tendsto.comp hexp
  convert hcut using 1 <;>
    simp [Function.comp_def, scalarEquation49MovingCutoff, scalarEquation49SoftCutoff,
      Real.one_rpow]

/-- Every scalar moving cutoff is measurable on the positive square-coordinate
half-line. -/
theorem aestronglyMeasurable_scalarEquation49MovingCutoff
    (beta : ℝ) (n : ℕ) :
    AEStronglyMeasurable (scalarEquation49MovingCutoff beta n)
      (volume.restrict (Ioi (0 : ℝ))) := by
  apply Continuous.aestronglyMeasurable
  unfold scalarEquation49MovingCutoff scalarEquation49SoftCutoff scalarLogTailPhase
  apply Continuous.rpow_const
  · have hsq : Continuous (fun x : ℝ => Real.sqrt x ^ 2) :=
      Real.continuous_sqrt.pow 2
    have hlog : Continuous (fun x : ℝ => Real.log (1 + Real.sqrt x ^ 2)) := by
      apply Continuous.log
      · exact continuous_const.add hsq
      intro x
      positivity
    exact continuous_const.add (Real.continuous_exp.comp
      ((hsq.sub continuous_const).sub (continuous_const.mul hlog)))
  intro t
  left
  positivity

/-- The literal scalar soft cutoff is between zero and one. -/
theorem abs_scalarEquation49MovingCutoff_le_one (beta : ℝ) (n : ℕ) (t : ℝ) :
    |scalarEquation49MovingCutoff beta n t| ≤ 1 := by
  unfold scalarEquation49MovingCutoff scalarEquation49SoftCutoff
  have hbase : 1 ≤ 1 + Real.exp (scalarLogTailPhase (n : ℝ) beta (Real.sqrt t)) := by
    linarith [Real.exp_pos (scalarLogTailPhase (n : ℝ) beta (Real.sqrt t))]
  have hnonneg : 0 ≤
      (1 + Real.exp (scalarLogTailPhase (n : ℝ) beta (Real.sqrt t))) ^ (-((1 : ℝ) / 2)) := by
    positivity
  rw [abs_of_nonneg hnonneg]
  exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)

/-- Concrete dominated-convergence consequence for the actual scalar
moving cutoff in the integrable range. -/
theorem tendsto_setIntegral_scalarEquation49MovingCutoff_nat
    {beta : ℝ} (hbeta : (1 : ℝ) / 2 < beta) :
    Tendsto
      (fun n : ℕ => ∫ t in Ioi (0 : ℝ),
        scalarEquation49Weight beta t * scalarEquation49MovingCutoff beta n t)
      atTop
      (nhds (∫ t in Ioi (0 : ℝ), scalarEquation49Weight beta t)) := by
  simpa using
    (tendsto_setIntegral_scalarEquation49Weight_mul_of_dominated hbeta
      (scalarEquation49MovingCutoff beta) (fun _ : ℝ => 1)
      (fun n => aestronglyMeasurable_scalarEquation49MovingCutoff beta n)
      (fun n t => abs_scalarEquation49MovingCutoff_le_one beta n t)
      (fun t => by
        simpa using (tendsto_scalarEquation49MovingCutoff_nat beta (t := t))))

end

end VPSP.R7LogTailScalarIntegrableMovingPhase

#print axioms VPSP.R7LogTailScalarIntegrableMovingPhase.tendsto_scalarLogTailPhase_nat_atBot
#print axioms VPSP.R7LogTailScalarIntegrableMovingPhase.tendsto_scalarEquation49MovingCutoff_nat
#print axioms VPSP.R7LogTailScalarIntegrableMovingPhase.aestronglyMeasurable_scalarEquation49MovingCutoff
#print axioms VPSP.R7LogTailScalarIntegrableMovingPhase.abs_scalarEquation49MovingCutoff_le_one
#print axioms VPSP.R7LogTailScalarIntegrableMovingPhase.tendsto_setIntegral_scalarEquation49MovingCutoff_nat
