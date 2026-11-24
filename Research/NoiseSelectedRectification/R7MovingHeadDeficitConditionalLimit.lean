import Research.NoiseSelectedRectification.R7CriticalMellinExactConstantAtom
import Research.NoiseSelectedRectification.R7CriticalNormalizerHeadBridgeAtom

/-!
# Moving critical head deficit: conditional exact second-order limit

This atom isolates the only remaining moving-head obstruction.  If a selected
critical-root sequence has (i) a convergent weighted head deficit and (ii) a
vanishing normalizer head/tail decomposition error, then the normalizer admits
an exact second-order limit with the Mellin constant `log 4`.
-/
namespace VPSP.R7MovingHeadDeficitConditionalLimit
open Filter MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalMellinExactConstantAtom
noncomputable section

/-- Exact second-order limit, conditional only on the moving-head deficit and
head/tail decomposition errors.  The theorem is deliberately explicit about
these two hypotheses; it does not hide the unresolved moving-head estimate. -/
theorem tendsto_normalizer_sub_log_root_of_deficit
    (T : ℕ → ℝ) (c : ℝ)
    (hTroot : ∀ n, 1 ≤ T n)
    (hT_atTop : Tendsto T atTop atTop)
    (hdef : Tendsto (fun n : ℕ =>
      ∫ t in Ioc 0 (T n),
        scalarEquation49Weight ((1 : ℝ) / 2) t *
          (1 - scalarEquation49SoftCutoff
            (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase
              (n : ℝ) ((1 : ℝ) / 2) (Real.sqrt t)))) atTop (nhds c))
    (herr : Tendsto (fun n : ℕ =>
      scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) -
        (∫ t in Ioc 0 (T n), scalarEquation49Weight ((1 : ℝ) / 2) t) +
        (∫ t in Ioc 0 (T n),
          scalarEquation49Weight ((1 : ℝ) / 2) t *
            (1 - scalarEquation49SoftCutoff
              (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase
                (n : ℝ) ((1 : ℝ) / 2) (Real.sqrt t)))) ) atTop (nhds 0)) :
    Tendsto (fun n : ℕ =>
      scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) - Real.log (T n)) atTop
      (nhds (Real.log 4 - c)) := by
  have hmass := tendsto_criticalMellinMass_sub_log_atTop_eq_log_four.comp hT_atTop
  have hsum := herr.add hmass
  have hsum' := hsum.sub hdef
  have hlim : Tendsto (fun n : ℕ =>
      scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) - Real.log (T n)) atTop
      (nhds (Real.log 4 - c)) := by
    convert hsum' using 1
    · funext n
      simp only [Function.comp_apply]
      ring
    · norm_num
  exact hlim

end
end VPSP.R7MovingHeadDeficitConditionalLimit

#print axioms VPSP.R7MovingHeadDeficitConditionalLimit.tendsto_normalizer_sub_log_root_of_deficit
