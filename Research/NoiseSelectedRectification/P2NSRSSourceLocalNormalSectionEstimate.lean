import Research.NoiseSelectedRectification.P2NSRSPhysicalBaseIncidence
import Research.NoiseSelectedRectification.P2ProductSectionDomination

/-!
# Source-local normal-window rectangle estimate

For a single owned COV source, its literal normal-window times frozen
physical-base footprint has the expected product charge.  This is local to
one source: it does not use canonical allocation, a finite head, or a global
reassembly.  The normal factor is left as the actual integral over the chosen
window rather than being replaced by a whole-space Gaussian constant.
-/

namespace VPSP.P2NSRSSourceLocalNormalSectionEstimate

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2ProductSectionDomination

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

abbrev SourceNormal (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :=
  (fderiv ℝ data.forward x).toLinearMap.range

abbrev SourceTangent (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :=
  (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker

/-- A literal product rectangle based at one owned COV source is bounded by
its actual selected normal-window mass times the charge of its frozen physical
base footprint.  The COV certificate is used only to derive Borelness of that
actual footprint. -/
theorem lintegral_sourceLocal_normalWindow_times_baseFootprint_le
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)} (hcell : MeasurableSet cell)
    (hsource : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r)
    {mu : Measure (SourceNormal data (x : NSRSAmbient d))}
    {nu : Measure (SourceTangent data (x : NSRSAmbient d))}
    [SFinite mu] [SFinite nu]
    (normalWindow : Set (SourceNormal data (x : NSRSAmbient d)))
    (hwindow : MeasurableSet normalWindow)
    (weight : SourceNormal data (x : NSRSAmbient d) ×
      SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (normalGaussian : SourceNormal data (x : NSRSAmbient d) → ℝ≥0∞)
    (baseWeight : SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (henvelope : ∀ p ∈ normalWindow ×ˢ
      canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d) cell,
      weight p ≤ normalGaussian p.1 * baseWeight p.2)
    (hnormal : Measurable normalGaussian) (hbase : Measurable baseWeight) :
    ∫⁻ p in normalWindow ×ˢ
      canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d) cell,
        weight p ∂(mu.prod nu) ≤
      (∫⁻ a in normalWindow, normalGaussian a ∂mu) *
        (∫⁻ t in canonicalOwnedBaseFootprint data hclean
          (x : NSRSAmbient d) cell, baseWeight t ∂nu) := by
  apply lintegral_sectionControlled_le_productEnvelope
    (normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean
      (x : NSRSAmbient d) cell)
    normalWindow (canonicalOwnedBaseFootprint data hclean
      (x : NSRSAmbient d) cell) hwindow
  · exact measurableSet_canonicalOwnedBaseFootprint data hclean howner alpha x r c
      hcertificate hcell hsource
  · exact Subset.rfl
  · exact henvelope
  · exact hnormal
  · exact hbase

end
end VPSP.P2NSRSSourceLocalNormalSectionEstimate

#print axioms VPSP.P2NSRSSourceLocalNormalSectionEstimate.lintegral_sourceLocal_normalWindow_times_baseFootprint_le
