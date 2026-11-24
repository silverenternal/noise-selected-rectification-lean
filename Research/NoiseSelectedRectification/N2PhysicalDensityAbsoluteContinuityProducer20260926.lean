import Mathlib.MeasureTheory.Measure.WithDensity
import Research.NoiseSelectedRectification.N2PhysicalDensityBoundedTransfer20260926

/-!
# N2 producer: bounded physical densities supply the nullity gate

This is a genuine producer for the source-to-physical absolute-continuity
interface.  Whenever a proposed physical cell measure is represented as a
`withDensity` of the intrinsic source measure, absolute continuity is automatic;
no Hausdorff, chart, or coarea identification is asserted here.
-/
namespace VPSP.N2PhysicalDensityAbsoluteContinuityProducer20260926

open MeasureTheory
open scoped ENNReal

/-- A physical measure represented by a density over the source measure is
absolutely continuous with respect to that source measure. -/
theorem withDensity_physical_absolutelyContinuous
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ≥0∞) :
    μ.withDensity w ≪ μ := by
  exact MeasureTheory.withDensity_absolutelyContinuous μ w

/-- The same producer after restricting to an allocation cell. -/
theorem restricted_withDensity_physical_absolutelyContinuous
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ≥0∞) (cell : Set X) :
    (μ.restrict cell).withDensity w ≪ μ.restrict cell := by
  exact MeasureTheory.withDensity_absolutelyContinuous (μ.restrict cell) w


/-- A bounded density also yields a quantitative physical-mass bound on every
measurable cell.  This is the measure-level form consumed by physical Spec
callers once the withDensity and a.e. bound certificates are available. -/
theorem withDensity_measure_le_const_mul
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X → ℝ≥0∞} {C : ℝ≥0∞}
    (hbound : ∀ᵐ x ∂μ, w x ≤ C) {s : Set X} (hs : MeasurableSet s) :
    μ.withDensity w s ≤ C * μ s := by
  rw [withDensity_apply _ hs]
  have hbound_restrict : ∀ᵐ x ∂μ.restrict s, w x ≤ C := by
    apply (ae_restrict_iff' hs).2
    filter_upwards [hbound] with x hx
    intro _
    exact hx
  calc
    (∫⁻ x in s, w x ∂μ) ≤ ∫⁻ x in s, C ∂μ := by
      exact lintegral_mono_ae hbound_restrict
    _ = C * μ s := by
      rw [lintegral_const]
      simp

end VPSP.N2PhysicalDensityAbsoluteContinuityProducer20260926

#print axioms VPSP.N2PhysicalDensityAbsoluteContinuityProducer20260926.withDensity_physical_absolutelyContinuous
#print axioms VPSP.N2PhysicalDensityAbsoluteContinuityProducer20260926.restricted_withDensity_physical_absolutelyContinuous
