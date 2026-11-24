import Research.NoiseSelectedRectification.P2NSRSFinitePhysicalBaseOneTimeCharge
import Research.NoiseSelectedRectification.P2NSRSProductSaturatedSubcellCharge

/-!
# Finite product-saturated budget aggregation

For a finite rectangle refinement inside one owned source, product saturation
gives a normal-window estimate on every actual coordinate subcell.  A
physical-base charge-coherence condition identifies the frozen-chart base
charge with one common literal physical-base measure.  The finite one-time
charge theorem then collapses the sum of local charges to the measure of the
single restricted physical base.

This does not assert that the rectangles exhaust an ambient source head, nor
does it derive product saturation or charge coherence.
-/

namespace VPSP.P2NSRSFiniteProductSaturatedBudgetAggregation

open MeasureTheory Set
open scoped BigOperators ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSFinitePhysicalBaseOneTimeCharge
open VPSP.P2NSRSSourceLocalNormalSectionEstimate VPSP.P2NSRSProductSaturatedSubcellCharge

noncomputable section

/-- Finite aggregation of actual normal-coordinate subcell bounds.  The
`hcharge_coherent` premise is the minimal bridge between chart-footprint
charges and the common literal physical-base measure.  Once it is supplied,
the right side contains one charge of the whole restricted base rather than
one independently counted charge per rectangle. -/
theorem sum_lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_times_oneTimePhysicalBaseCharge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    (rectangle : ℕ → Set (NSRSAmbient d)) (N : ℕ)
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (hfinite : ∀ n, N ≤ n → rectangle n = ∅)
    (hsource : ∀ n, rectangle n ⊆ localCOVCellSource (x : NSRSAmbient d) r)
    {mu : Measure (SourceNormal data (x : NSRSAmbient d))}
    {nu : Measure (SourceTangent data (x : NSRSAmbient d))}
    [SFinite mu] [SFinite nu]
    (normalWindow : Set (SourceNormal data (x : NSRSAmbient d)))
    (hwindow : MeasurableSet normalWindow)
    (weight : SourceNormal data (x : NSRSAmbient d) ×
      SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (normalGaussian : SourceNormal data (x : NSRSAmbient d) → ℝ≥0∞)
    (baseWeight : SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (henvelope : ∀ n, ∀ p ∈ normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean
      (x : NSRSAmbient d)
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n),
      weight p ≤ normalGaussian p.1 * baseWeight p.2)
    (hnormal : Measurable normalGaussian) (hbase : Measurable baseWeight)
    (hproduct : ∀ n, canonicalOwnedCoordinateSubcell data hclean
      (x : NSRSAmbient d)
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n) ⊆
      normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d)
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n))
    (physicalBaseMeasure : Measure (NSRSAmbient d))
    (hcharge_coherent : ∀ n,
      (∫⁻ t in canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d)
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n),
          baseWeight t ∂nu) =
        physicalBaseMeasure (canonicalOwnedPhysicalBase data
          (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n))) :
    ∑ n ∈ Finset.range N,
      ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean (x : NSRSAmbient d)
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n),
        weight p ∂(mu.prod nu) ≤
      (∫⁻ a in normalWindow, normalGaussian a ∂mu) *
        physicalBaseMeasure (canonicalOwnedPhysicalBase data
          (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩ ⋃ n, rectangle n)) := by
  calc
    ∑ n ∈ Finset.range N,
        ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean (x : NSRSAmbient d)
          (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n),
          weight p ∂(mu.prod nu) ≤
        ∑ n ∈ Finset.range N, (∫⁻ a in normalWindow, normalGaussian a ∂mu) *
          (∫⁻ t in canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d)
            (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n),
            baseWeight t ∂nu) := by
      apply Finset.sum_le_sum
      intro n hn
      apply lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_baseFootprint
        data hclean howner alpha x r c hcertificate
      · exact measurableSet_nearLevelAllocatedRectanglePiece
          data hclean howner hnonescape hne rectangle hrectangle n
      · intro z hz
        exact hsource n hz.2.1
      · exact hwindow
      · exact hproduct n
      · exact henvelope n
      · exact hnormal
      · exact hbase
    _ = (∫⁻ a in normalWindow, normalGaussian a ∂mu) *
        ∑ n ∈ Finset.range N,
          (∫⁻ t in canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d)
            (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n),
            baseWeight t ∂nu) := by
      rw [Finset.mul_sum]
    _ = (∫⁻ a in normalWindow, normalGaussian a ∂mu) *
        ∑ n ∈ Finset.range N, physicalBaseMeasure (canonicalOwnedPhysicalBase data
          (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n)) := by
      simp_rw [hcharge_coherent]
    _ = (∫⁻ a in normalWindow, normalGaussian a ∂mu) *
        physicalBaseMeasure (canonicalOwnedPhysicalBase data
          (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩ ⋃ n, rectangle n)) := by
      rw [measure_canonicalOwnedPhysicalBase_restrictedAllocation_eq_sum_rectanglePieces
        data hclean howner hnonescape hne rectangle N hrectangle hfinite physicalBaseMeasure]

end

end VPSP.P2NSRSFiniteProductSaturatedBudgetAggregation

#print axioms VPSP.P2NSRSFiniteProductSaturatedBudgetAggregation.sum_lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_times_oneTimePhysicalBaseCharge
