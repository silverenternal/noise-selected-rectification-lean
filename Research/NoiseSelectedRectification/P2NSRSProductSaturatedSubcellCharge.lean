import Research.NoiseSelectedRectification.P2NSRSSourceLocalNormalSectionEstimate

/-!
# Product-saturated canonical subcell charge

This atom isolates a concrete sufficient condition for the unresolved G1-2
step.  A Borel subcell of one owned COV source is *product-saturated* when
its actual canonical normal/tangent representative is contained in a chosen
normal window times that same subcell's literal physical-base footprint.

Under that explicit geometric condition, the local product envelope controls
the whole coordinate subcell by the charge of its own literal base.  The
condition is not derived from canonical allocation: allocation can erase its
own zero section, as recorded by the allocation obstructions.
-/

namespace VPSP.P2NSRSProductSaturatedSubcellCharge

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSSourceLocalNormalSectionEstimate

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Product saturation forces every selected normal section of the actual
coordinate subcell to lie in the same literal physical-base footprint. -/
theorem canonicalOwnedTangentSection_subset_baseFootprint_of_productSaturated
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d))
    (normalWindow : Set (SourceNormal data x))
    (hproduct : canonicalOwnedCoordinateSubcell data hclean x cell ⊆
      normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean x cell)
    (a : SourceNormal data x) :
    canonicalOwnedTangentSection data hclean x a cell ⊆
      canonicalOwnedBaseFootprint data hclean x cell := by
  intro t ht
  exact (hproduct ht).2

/-- A product-saturated canonical subcell has a literal-base charge bound.
The left side is the actual Borel coordinate representative of the subcell,
not a replacement product rectangle.  Thus this gives a direct, checkable
sufficient interface from a refined physical cell to its own base charge. -/
theorem lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_baseFootprint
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
    (hproduct : canonicalOwnedCoordinateSubcell data hclean
      (x : NSRSAmbient d) cell ⊆ normalWindow ×ˢ
        canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d) cell)
    (weight : (SourceNormal data (x : NSRSAmbient d)) ×
      (SourceTangent data (x : NSRSAmbient d)) → ℝ≥0∞)
    (normalGaussian : SourceNormal data (x : NSRSAmbient d) → ℝ≥0∞)
    (baseWeight : SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (henvelope : ∀ p ∈ normalWindow ×ˢ
      canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d) cell,
      weight p ≤ normalGaussian p.1 * baseWeight p.2)
    (hnormal : Measurable normalGaussian) (hbase : Measurable baseWeight) :
    ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean
      (x : NSRSAmbient d) cell, weight p ∂(mu.prod nu) ≤
      (∫⁻ a in normalWindow, normalGaussian a ∂mu) *
        (∫⁻ t in canonicalOwnedBaseFootprint data hclean
          (x : NSRSAmbient d) cell, baseWeight t ∂nu) := by
  calc
    ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean
        (x : NSRSAmbient d) cell, weight p ∂(mu.prod nu) ≤
        ∫⁻ p in normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean
          (x : NSRSAmbient d) cell, weight p ∂(mu.prod nu) :=
      lintegral_mono_set hproduct
    _ ≤ (∫⁻ a in normalWindow, normalGaussian a ∂mu) *
        (∫⁻ t in canonicalOwnedBaseFootprint data hclean
          (x : NSRSAmbient d) cell, baseWeight t ∂nu) :=
      lintegral_sourceLocal_normalWindow_times_baseFootprint_le data hclean howner
        alpha x r c hcertificate hcell hsource normalWindow hwindow weight
        normalGaussian baseWeight henvelope hnormal hbase

end
end VPSP.P2NSRSProductSaturatedSubcellCharge

#print axioms VPSP.P2NSRSProductSaturatedSubcellCharge.canonicalOwnedTangentSection_subset_baseFootprint_of_productSaturated
#print axioms VPSP.P2NSRSProductSaturatedSubcellCharge.lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_baseFootprint
