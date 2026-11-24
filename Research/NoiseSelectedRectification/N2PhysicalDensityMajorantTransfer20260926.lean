import Research.NoiseSelectedRectification.N2PhysicalDensityBoundedTransfer20260926

/-!
# Physical density plus source majorant transfer

This is the direct consumer of the bounded-density interface.  If a source
integrand is dominated by a source majorant and the physical density is
bounded by `C`, the physical `withDensity` integral is bounded by `C` times
the source majorant integral.  The density, measurability, and transport
certificates remain explicit caller data.
-/
namespace VPSP.N2PhysicalDensityMajorantTransfer20260926

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

theorem lintegral_restrict_withDensity_le_const_mul_majorant
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α}
    {w g M : α → ℝ≥0∞} {C : ℝ≥0∞}
    (_hs : MeasurableSet s)
    (hw : AEMeasurable w (μ.restrict s))
    (hg : AEMeasurable g (μ.restrict s))
    (_hM : AEMeasurable M (μ.restrict s))
    (hC : C ≠ ∞)
    (hwd : ∀ᵐ x ∂(μ.restrict s), w x ≤ C)
    (hgm : ∀ᵐ x ∂(μ.restrict s), g x ≤ M x) :
    (∫⁻ x, g x ∂((μ.restrict s).withDensity w)) ≤
      C * ∫⁻ x, M x ∂(μ.restrict s) := by
  have hdensity :
      (∫⁻ x, g x ∂((μ.restrict s).withDensity w)) ≤
        C * ∫⁻ x, g x ∂(μ.restrict s) :=
    VPSP.N2PhysicalDensityBoundedTransfer20260926.lintegral_withDensity_le_const_mul
      hw hg hC hwd
  have hsource :
      (∫⁻ x, g x ∂(μ.restrict s)) ≤ ∫⁻ x, M x ∂(μ.restrict s) := by
    exact lintegral_mono_ae hgm
  exact hdensity.trans (by simpa [mul_comm] using (mul_le_mul_right hsource C))

end
end VPSP.N2PhysicalDensityMajorantTransfer20260926

#print axioms VPSP.N2PhysicalDensityMajorantTransfer20260926.lintegral_restrict_withDensity_le_const_mul_majorant
