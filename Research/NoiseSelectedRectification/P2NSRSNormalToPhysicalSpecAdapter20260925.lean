import Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant

/-!
# Typed normal-to-physical `Spec` adapter

The compact normal-head estimate does not itself inhabit
`P2NSRSPhysicalMajorant.Spec`: its domination is on normal coordinates, while
`Spec` requires domination on physical cells.  This adapter exposes the exact
missing transport field.  Once supplied, construction of `Spec` is mechanical.
-/

namespace VPSP.P2NSRSNormalToPhysicalSpecAdapter

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSPhysicalMajorant

noncomputable section

structure TransportCertificate
    {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι]
    (μ : Measure X) (ν : Measure Y) (S : Set X)
    (g : ℝ → X → ℝ≥0∞) (ownerMass : ι → ℝ≥0∞)
    (profileScale : ℝ → ℝ≥0∞) : Type _ where
  epsilonMax : ℝ
  epsilonMax_pos : 0 < epsilonMax
  scale_pos : ∀ ε, 0 < ε → ε < epsilonMax → 0 < profileScale ε
  scale_finite : ∀ ε, 0 < ε → ε < epsilonMax → profileScale ε ≠ ∞
  cell : ι → Set X
  normalCell : ι → Set Y
  normalKernel : ℝ → ι → Y → ℝ≥0∞
  normalMajorant : ι → Y → ℝ≥0∞
  majorant : ι → X → ℝ≥0∞
  measurable_cell : ∀ i, MeasurableSet (cell i)
  measurable_normalCell : ∀ i, MeasurableSet (normalCell i)
  measurable_majorant : ∀ i, AEMeasurable (majorant i) (μ.restrict (cell i))
  pairwise_disjoint : Pairwise (Function.onFun Disjoint cell)
  covers : (⋃ i, cell i) = S
  measurable_g : ∀ ε, 0 < ε → ε < epsilonMax → ∀ i,
    AEMeasurable (g ε) (μ.restrict (cell i))
  /-- Normal-coordinate compact-head domination. -/
  normal_dominates : ∀ ε, 0 < ε → ε < epsilonMax → ∀ i,
    ∀ᵐ y ∂ν.restrict (normalCell i),
      normalKernel ε i y ≤ normalMajorant i y
  /-- Genuine normal-to-physical transport obligation.  Compact normal DCT
  alone cannot provide this physical statement. -/
  physical_dominates : ∀ ε, 0 < ε → ε < epsilonMax → ∀ i,
    ∀ᵐ x ∂μ.restrict (cell i), g ε x / profileScale ε ≤ majorant i x
  summable : (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cell i)) ≠ ∞
  cellBound : ∀ ε, 0 < ε → ε < epsilonMax → ∀ i,
    ∫⁻ x, g ε x ∂μ.restrict (cell i) ≤ profileScale ε * ownerMass i

def TransportCertificate.toSpec
    {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι]
    {μ : Measure X} {ν : Measure Y} {S : Set X}
    {g : ℝ → X → ℝ≥0∞} {ownerMass : ι → ℝ≥0∞}
    {profileScale : ℝ → ℝ≥0∞}
    (T : TransportCertificate μ ν S g ownerMass profileScale) :
    Spec μ S g ownerMass profileScale :=
  { epsilonMax := T.epsilonMax
    epsilonMax_pos := T.epsilonMax_pos
    scale_pos := T.scale_pos
    scale_finite := T.scale_finite
    cell := T.cell
    majorant := T.majorant
    measurable_cell := T.measurable_cell
    measurable_majorant := T.measurable_majorant
    pairwise_disjoint := T.pairwise_disjoint
    covers := T.covers
    measurable_g := T.measurable_g
    dominates := T.physical_dominates
    summable := T.summable
    cellBound := T.cellBound }

end
end VPSP.P2NSRSNormalToPhysicalSpecAdapter

#print axioms VPSP.P2NSRSNormalToPhysicalSpecAdapter.TransportCertificate.toSpec
