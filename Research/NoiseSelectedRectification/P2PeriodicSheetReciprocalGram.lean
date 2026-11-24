import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative
namespace VPSP.P2PeriodicSheetReciprocalGram
open Topology
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P1PeriodicMixedCodimensionWitness
noncomputable section

/-- The periodic witness has a continuous reciprocal intrinsic normal Gram
along its literal sheet parameter. -/
theorem continuous_periodicSheet_reciprocal_normalGram :
    Continuous (fun s : ℝ =>
      (periodicNSRSSkeleton.normalGram
        (pairToPlane (periodicSheetPoint s)))⁻¹) := by
  rw [show (fun s : ℝ =>
      (periodicNSRSSkeleton.normalGram
        (pairToPlane (periodicSheetPoint s)))⁻¹) =
      (fun s : ℝ => (Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2))⁻¹) by
        funext s
        rw [periodicNSRSSkeleton_normalGram_on_sheet]]
  apply Continuous.inv₀
  · exact Real.continuous_sqrt.comp
      (continuous_const.add ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).pow 2))
  · intro s
    exact ne_of_gt (by positivity : 0 < Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2))

end
end VPSP.P2PeriodicSheetReciprocalGram
#print axioms VPSP.P2PeriodicSheetReciprocalGram.continuous_periodicSheet_reciprocal_normalGram
