import Research.NoiseSelectedRectification.R7LogTailCriticalFullHeadAtom

/-!
# Moving critical-head deficit: explicit split/Cauchy criterion

The literal moving deficit is the finite-head integral of
`criticalWeightedDeficit`.  Existing estimates control the first and second
halves separately, but do not yet show that either contribution vanishes.
This atom records the exact split and the resulting criterion.  It is tied to
the actual equation-(49) weight/cutoff, rather than an abstract bounded
sequence; no convergence of the two pieces is assumed implicitly.
-/

namespace VPSP.R7MovingHeadDeficitSplitCriterion20260918

open Filter MeasureTheory Set Topology
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom
open VPSP.R7LogTailCriticalFullHeadAtom
open VPSP.R7LogTailCriticalSecondHalfAtom

noncomputable section

/-- The literal finite moving-head loss at a physical cutoff/root pair. -/
def movingHeadDeficit (L T : ℝ) : ℝ :=
  ∫ t in Ioc 0 T, criticalWeightedDeficit L t

/-- Exact decomposition of the actual finite-head deficit into its two
halves.  The root and nonnegativity hypotheses provide the integrability
needed by `setIntegral_union`; this is an identity, not an estimate. -/
theorem movingHeadDeficit_eq_halves {L T : ℝ}
    (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    movingHeadDeficit L T =
      (∫ t in Ioc 0 (T / 2), criticalWeightedDeficit L t) +
        ∫ t in Ioc (T / 2) T, criticalWeightedDeficit L t := by
  unfold movingHeadDeficit
  have hset : Ioc 0 (T / 2) ∪ Ioc (T / 2) T = Ioc 0 T :=
    Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  rw [← hset]
  exact setIntegral_union
    (Ioc_disjoint_Ioc.mpr (by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]))
    measurableSet_Ioc
    (integrableOn_criticalWeightedDeficit_firstHalf hT rootT)
    (integrableOn_criticalWeightedDeficit_secondHalf hT rootT)

/-- Cauchy/tail criterion for the *actual* moving deficit: if the literal
first-half and second-half losses both tend to zero along a root sequence,
then the full moving-head deficit tends to zero.  The hypotheses are stated
as the two concrete set integrals, so the unresolved analytic work is visible
and cannot be mistaken for a consequence of boundedness alone. -/
theorem tendsto_movingHeadDeficit_zero_of_halves
    (L T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n, scalarLogTailPhase 1 (L n) ((1 : ℝ) / 2) (T n) = 0)
    (hfirst : Tendsto (fun n =>
      ∫ t in Ioc 0 (T n / 2), criticalWeightedDeficit (L n) t)
      atTop (𝓝 0))
    (hsecond : Tendsto (fun n =>
      ∫ t in Ioc (T n / 2) (T n), criticalWeightedDeficit (L n) t)
      atTop (𝓝 0)) :
    Tendsto (fun n => movingHeadDeficit (L n) (T n)) atTop (𝓝 0) := by
  have hsum := hfirst.add hsecond
  have hsum0 : Tendsto (fun n =>
      (∫ t in Ioc 0 (T n / 2), criticalWeightedDeficit (L n) t) +
        ∫ t in Ioc (T n / 2) (T n), criticalWeightedDeficit (L n) t)
      atTop (𝓝 0) := by simpa using hsum
  exact hsum0.congr' (Filter.Eventually.of_forall (fun n => by
    change
      (∫ t in Ioc 0 (T n / 2), criticalWeightedDeficit (L n) t) +
          ∫ t in Ioc (T n / 2) (T n), criticalWeightedDeficit (L n) t =
        movingHeadDeficit (L n) (T n)
    rw [movingHeadDeficit_eq_halves (hT n) (hroot n)]))

end
end VPSP.R7MovingHeadDeficitSplitCriterion20260918

#print axioms VPSP.R7MovingHeadDeficitSplitCriterion20260918.movingHeadDeficit_eq_halves
#print axioms VPSP.R7MovingHeadDeficitSplitCriterion20260918.tendsto_movingHeadDeficit_zero_of_halves
