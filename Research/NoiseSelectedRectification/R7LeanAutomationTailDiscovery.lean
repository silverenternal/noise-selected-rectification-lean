import Research.NoiseSelectedRectification.R7CriticalUniformTailMassAtom

/-!
# R7 automation-discovery replay: uniform tail

This is a bounded proof-search replay on a live R7 bottleneck.  `exact?`
finds the already kernel-checked uniform tail theorem once the literal
integrand and hypotheses have been made explicit.  The exported replay uses
the suggested stable term rather than depending on search at build time.
-/

namespace VPSP.R7LeanAutomationTailDiscovery

open MeasureTheory Set
open VPSP.R7CriticalUniformTailMassAtom
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms

noncomputable section

/-- Search probe.  Running this file reports the candidate which is copied
into `uniform_tail_mass_discovery_replay` below. -/
theorem uniform_tail_mass_search_probe {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioi T, criticalActualIntegrand L t) ≤ 4 := by
  exact?

/-- Stable replay of the candidate found by `exact?`; this adds no new
mathematical assertion beyond the imported tail theorem. -/
theorem uniform_tail_mass_discovery_replay {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioi T, criticalActualIntegrand L t) ≤ 4 := by
  exact criticalActualIntegrand_tail_setIntegral_le_four hT rootT

/-- Arithmetic normalization used when converting the R7 tail to the
standard Mathlib exponential integral interface. -/
theorem shifted_tail_exponent_normal_form (T t : ℝ) :
    -(t - T) / 4 = T / 4 + (-((1 : ℝ) / 4) * t) := by
  ring

end
end VPSP.R7LeanAutomationTailDiscovery

#print axioms VPSP.R7LeanAutomationTailDiscovery.uniform_tail_mass_search_probe
#print axioms VPSP.R7LeanAutomationTailDiscovery.uniform_tail_mass_discovery_replay
#print axioms VPSP.R7LeanAutomationTailDiscovery.shifted_tail_exponent_normal_form
