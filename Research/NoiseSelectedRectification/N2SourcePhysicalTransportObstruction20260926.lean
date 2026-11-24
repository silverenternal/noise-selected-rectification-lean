import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# N2 source-to-physical transport obstruction

An intrinsic source integral estimate cannot by itself imply a physical
Hausdorff/COV estimate when the two measures are unrelated.  This tiny
countermodel records the missing transport hypothesis explicitly.
-/
namespace VPSP.N2SourcePhysicalTransportObstruction20260926

open Set MeasureTheory
open scoped ENNReal

/-- Zero source mass gives a vacuous source integral bound while an unrelated
    physical measure still charges the whole space. -/
theorem source_integral_bound_does_not_imply_physical_mass_bound :
    ∃ (μ ν : Measure ℝ) (g : ℝ → ℝ≥0∞),
      (∫⁻ x, g x ∂μ) = 0 ∧ ν Set.univ = 1 := by
  refine ⟨0, Measure.dirac (0 : ℝ), (fun _ => 0), ?_, ?_⟩
  · simp
  · simp

end VPSP.N2SourcePhysicalTransportObstruction20260926

#print axioms VPSP.N2SourcePhysicalTransportObstruction20260926.source_integral_bound_does_not_imply_physical_mass_bound

namespace VPSP.N2SourcePhysicalTransportObstruction20260926

open Set MeasureTheory
open scoped ENNReal

/-- Strong logical form: without a relation between the measures, no source
    zero-integral hypothesis can force zero physical mass. -/
theorem not_forall_source_zero_implies_physical_zero :
    ¬ (∀ (μ ν : Measure ℝ) (g : ℝ → ℝ≥0∞),
      (∫⁻ x, g x ∂μ) = 0 → ν Set.univ = 0) := by
  intro h
  have hbad := h 0 (Measure.dirac (0 : ℝ)) (fun _ => 0) (by simp)
  simpa using hbad

end VPSP.N2SourcePhysicalTransportObstruction20260926

#print axioms VPSP.N2SourcePhysicalTransportObstruction20260926.not_forall_source_zero_implies_physical_zero
