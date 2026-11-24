import Research.NoiseSelectedRectification.R7TaggedMeasureExhaustion20260923
import Research.NoiseSelectedRectification.R7NormalizedFiniteWindowTransport20260923

/-!
# R7 normalized tagged-coordinate measure exhaustion

For one fixed Borel normal window `J`, this atom scales the already certified
raw tagged annulus exhaustion by the verified physical normalizer.  It proves
setwise convergence of the resulting concrete normalized measures.  It does
not assert an unbounded coordinate law, convergence between changing normal
windows, or total variation convergence.
-/
namespace VPSP.R7NormalizedTaggedMeasureExhaustion20260923

open Filter MeasureTheory Set Topology
open VPSP.R7TaggedMeasureExhaustion20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
noncomputable section

/-- The normalized concrete tagged image of the `n`th strictly-positive square
annulus, for a fixed normal window. -/
noncomputable def r7NormalizedTaggedAnnulusMeasure (L beta : ℝ) (J : Set ℝ) (n : ℕ) :
    Measure ((ℝ × ℝ) × ℝ) :=
  r7PhysicalNormalizerInv L beta • r7TaggedAnnulusMeasure L beta J n

/-- The normalized concrete full tagged target image for a fixed normal window.
This is a definition by a checked global scalar; it does not identify it with
any unproved full posterior coordinate pushforward. -/
noncomputable def r7NormalizedTaggedTargetMeasure (L beta : ℝ) (J : Set ℝ) :
    Measure ((ℝ × ℝ) × ℝ) :=
  r7PhysicalNormalizerInv L beta • r7TaggedTargetMeasure L beta J

lemma monotone_r7NormalizedTaggedAnnulusMeasure (L beta : ℝ) (J : Set ℝ) :
    Monotone (r7NormalizedTaggedAnnulusMeasure L beta J) := by
  intro m n hmn
  exact smul_le_smul_left _ (monotone_r7TaggedAnnulusMeasure L beta J hmn)

/-- On every Borel tagged-coordinate event, the normalized concrete annular
measures converge to the normalized concrete full tagged target measure. -/
theorem tendsto_r7NormalizedTaggedAnnulusMeasure_apply
    (L beta : ℝ) (J : Set ℝ) (s : Set ((ℝ × ℝ) × ℝ)) (hs : MeasurableSet s) :
    Tendsto (fun n : ℕ => r7NormalizedTaggedAnnulusMeasure L beta J n s) atTop
      (𝓝 (r7NormalizedTaggedTargetMeasure L beta J s)) := by
  have hraw := tendsto_r7TaggedAnnulusMeasure_apply L beta J s hs
  have hscaled : Tendsto
      (fun n : ℕ => r7PhysicalNormalizerInv L beta * r7TaggedAnnulusMeasure L beta J n s)
      atTop
      (𝓝 (r7PhysicalNormalizerInv L beta * r7TaggedTargetMeasure L beta J s)) := by
    simpa [Function.comp_def] using
      ((ENNReal.continuous_const_mul (r7PhysicalNormalizerInv_ne_top L beta)).tendsto
        (r7TaggedTargetMeasure L beta J s)).comp hraw
  simpa only [r7NormalizedTaggedAnnulusMeasure, r7NormalizedTaggedTargetMeasure,
    Measure.smul_apply, smul_eq_mul] using hscaled

end
end VPSP.R7NormalizedTaggedMeasureExhaustion20260923

#print axioms VPSP.R7NormalizedTaggedMeasureExhaustion20260923.monotone_r7NormalizedTaggedAnnulusMeasure
#print axioms VPSP.R7NormalizedTaggedMeasureExhaustion20260923.tendsto_r7NormalizedTaggedAnnulusMeasure_apply
