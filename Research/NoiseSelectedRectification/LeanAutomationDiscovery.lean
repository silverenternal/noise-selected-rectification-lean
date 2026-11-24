import Research.NoiseSelectedRectification.P2NSRSFixedLevelSlice

namespace VPSP.LeanAutomationDiscovery
open VPSP.P2NSRSFixedLevelSlice
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton

/-- Replayable automation probe: search the imported project declarations. -/
theorem norm_fderiv_probe
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (k : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    ‖fderiv ℝ (inverseTangentSlice data hclean x)
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 k‖ = ‖k‖ := by
  exact?

/-- Aesop can discharge the propositional shell around an existing local fact;
this is intentionally a tiny search experiment, not a promoted bridge. -/
theorem aesop_shell_probe (P Q : Prop) (h : P) (hq : P → Q) : Q := by
  aesop


/-- A genuine N1 area-squeeze scalar side goal: a nonnegative Jacobian
window factor cannot increase a nonnegative cell mass.  This is only the
scalar arithmetic sub-obligation, not the area formula. -/
theorem area_squeeze_scalar_probe (μ δ : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) :
    (1 - δ) * μ ≤ μ := by
  fail_if_success exact?
  nlinarith

end VPSP.LeanAutomationDiscovery
#print axioms VPSP.LeanAutomationDiscovery.norm_fderiv_probe
#print axioms VPSP.LeanAutomationDiscovery.aesop_shell_probe
#print axioms VPSP.LeanAutomationDiscovery.area_squeeze_scalar_probe
