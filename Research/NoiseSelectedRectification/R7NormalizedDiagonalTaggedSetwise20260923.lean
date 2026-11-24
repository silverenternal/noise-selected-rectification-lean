import Research.NoiseSelectedRectification.R7DiagonalDoubleExhaustion20260923
import Research.NoiseSelectedRectification.R7NormalizedFiniteWindowTransport20260923

/-!
# R7 normalized diagonal tagged setwise exhaustion

The concrete diagonal normal/square truncations are scaled by the verified
physical normalizer.  Their tagged-coordinate images converge on every Borel
event to the corresponding concrete full normalized tagged target measure.
This is setwise convergence; it makes no total-variation assertion.
-/
namespace VPSP.R7NormalizedDiagonalTaggedSetwise20260923

open Filter MeasureTheory Set Topology
open VPSP.R7DiagonalDoubleExhaustion20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7PhysicalNormalizerPhaseBridge20260918
noncomputable section

/-- Normalizer-scaled concrete diagonal tagged target measure. -/
noncomputable def r7NormalizedDiagonalTaggedMeasure (L beta : ℝ) (n : ℕ) :
    Measure ((ℝ × ℝ) × ℝ) :=
  r7PhysicalNormalizerInv L beta • r7DiagonalTaggedMeasure L beta n

/-- Normalizer-scaled concrete full tagged target measure. -/
noncomputable def r7NormalizedFullTaggedTargetMeasure (L beta : ℝ) :
    Measure ((ℝ × ℝ) × ℝ) :=
  r7PhysicalNormalizerInv L beta • r7FullTaggedTargetMeasure L beta

/-- On every Borel tagged event, normalized concrete diagonal restrictions
converge to the normalized full tagged target measure. -/
theorem tendsto_r7NormalizedDiagonalTaggedMeasure_apply
    (L beta : ℝ) (s : Set ((ℝ × ℝ) × ℝ)) (hs : MeasurableSet s) :
    Tendsto (fun n : ℕ => r7NormalizedDiagonalTaggedMeasure L beta n s) atTop
      (𝓝 (r7NormalizedFullTaggedTargetMeasure L beta s)) := by
  have hraw := tendsto_r7DiagonalTaggedMeasure_apply L beta s hs
  have hscaled : Tendsto
      (fun n : ℕ => r7PhysicalNormalizerInv L beta * r7DiagonalTaggedMeasure L beta n s)
      atTop
      (𝓝 (r7PhysicalNormalizerInv L beta * r7FullTaggedTargetMeasure L beta s)) := by
    simpa [Function.comp_def] using
      ((ENNReal.continuous_const_mul (r7PhysicalNormalizerInv_ne_top L beta)).tendsto
        (r7FullTaggedTargetMeasure L beta s)).comp hraw
  simpa only [r7NormalizedDiagonalTaggedMeasure, r7NormalizedFullTaggedTargetMeasure,
    Measure.smul_apply, smul_eq_mul] using hscaled

/-- The concrete full normalized tagged target has total mass one. -/
theorem r7NormalizedFullTaggedTargetMeasure_univ (L beta : ℝ) :
    r7NormalizedFullTaggedTargetMeasure L beta Set.univ = 1 := by
  rw [r7NormalizedFullTaggedTargetMeasure, Measure.smul_apply,
    r7FullTaggedTargetMeasure_univ]
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ Set.univ)
    (scalarPhysicalPosteriorMeasure_eq_normalizerInv_smul_raw L beta)
  rw [scalarPhysicalPosteriorMeasure_univ] at h
  simpa only [Measure.smul_apply, smul_eq_mul] using h.symm

/-- Total normalized diagonal tagged masses converge to one. -/
theorem tendsto_r7NormalizedDiagonalTaggedMeasure_univ (L beta : ℝ) :
    Tendsto (fun n : ℕ => r7NormalizedDiagonalTaggedMeasure L beta n Set.univ) atTop
      (𝓝 1) := by
  rw [← r7NormalizedFullTaggedTargetMeasure_univ L beta]
  exact tendsto_r7NormalizedDiagonalTaggedMeasure_apply L beta Set.univ MeasurableSet.univ

end
end VPSP.R7NormalizedDiagonalTaggedSetwise20260923

#print axioms VPSP.R7NormalizedDiagonalTaggedSetwise20260923.tendsto_r7NormalizedDiagonalTaggedMeasure_apply
#print axioms VPSP.R7NormalizedDiagonalTaggedSetwise20260923.r7NormalizedFullTaggedTargetMeasure_univ
#print axioms VPSP.R7NormalizedDiagonalTaggedSetwise20260923.tendsto_r7NormalizedDiagonalTaggedMeasure_univ
