import Research.NoiseSelectedRectification.P2N3FixedCellNormalizedRemainderBridge20260925
import Research.NoiseSelectedRectification.P2NSRSInverseImageSubcell20260925

/-!
# N2/N3 inverse-chart image ratio assembly

This module supplies the explicit chart-image/source-subcell bridge needed when
an allocated source cell is consumed through a physical inverse map.  The
chart-agreement premise is retained: disjointification by itself does not
supply it.  Once agreement is supplied, physical set integrals over the
inverse chart image are literally source-subcell integrals, so the normalized
remainder ratio theorem applies without any implicit image identification.
-/

namespace VPSP.N2InverseChartImageRatioAssembly20260925

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSInverseImageSubcell20260925
open VPSP.P2N3FixedCellNormalizedRemainderBridge20260925

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] {μ : Measure X}

/-- A source-subcell normalized ratio descends to the physical inverse-chart
image when the inverse agrees with the chart inverse on that image.  The
remainder decomposition and all normalized limits remain explicit source-side
caller obligations. -/
theorem tendsto_inverseChartImage_ratio_of_source_remainder
    (chart : OpenPartialHomeomorph X Y) (Xi : Y → X)
    (S cell R : Set X) (num den : ℝ → X → ℝ) (scale : ℝ → ℝ)
    (L D : ℝ) {l : Filter ℝ}
    (_hcell : MeasurableSet cell)
    (hcell_sub : cell ⊆ chart.source)
    (hagree : ∀ q ∈ chart '' cell, Xi q = chart.symm q)
    (hnum_decomp : ∀ ε, (∫ x in S, num ε x ∂μ) =
      (∫ x in cell, num ε x ∂μ) + (∫ x in R, num ε x ∂μ))
    (hden_decomp : ∀ ε, (∫ x in S, den ε x ∂μ) =
      (∫ x in cell, den ε x ∂μ) + (∫ x in R, den ε x ∂μ))
    (hnum_full : Tendsto (fun ε =>
      (∫ x in S, num ε x ∂μ) / scale ε) l (𝓝 L))
    (hden_full : Tendsto (fun ε =>
      (∫ x in S, den ε x ∂μ) / scale ε) l (𝓝 D))
    (hnum_rem : Tendsto (fun ε =>
      (∫ x in R, num ε x ∂μ) / scale ε) l (𝓝 0))
    (hden_rem : Tendsto (fun ε =>
      (∫ x in R, den ε x ∂μ) / scale ε) l (𝓝 0))
    (hscale : ∀ᶠ ε in l, scale ε ≠ 0)
    (hD : D ≠ 0) :
    Tendsto (fun ε =>
      (∫ x in Xi '' (chart '' cell), num ε x ∂μ) /
        (∫ x in Xi '' (chart '' cell), den ε x ∂μ)) l (𝓝 (L / D)) := by
  have heq : Xi '' (chart '' cell) = cell :=
    inverse_image_chart_image_eq_subcell chart Xi cell hcell_sub hagree
  have hratio : Tendsto (fun ε =>
      (∫ x in cell, num ε x ∂μ) /
        (∫ x in cell, den ε x ∂μ)) l (𝓝 (L / D)) :=
    tendsto_setIntegral_ratio_of_remainder S cell R num den scale L D
      hnum_decomp hden_decomp hnum_full hden_full hnum_rem hden_rem
      hscale hD
  simpa only [heq] using hratio

end
end VPSP.N2InverseChartImageRatioAssembly20260925

#print axioms VPSP.N2InverseChartImageRatioAssembly20260925.tendsto_inverseChartImage_ratio_of_source_remainder
