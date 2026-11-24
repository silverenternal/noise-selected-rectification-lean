import Research.NoiseSelectedRectification.P2NSRSProductSaturatedSubcellCharge

/-!
# Cylindrical normal domains for one canonical NSR-S subcell

This atom isolates a chart-level condition which can be checked directly on a
chosen physical subcell: in its existing frozen normal/tangent chart,
membership factors into a normal window and a tangent domain independent of
the normal coordinate.  It is stronger than Borelness, but it does not assume
an ambient reassembly, an allocated owner map, or a charge inequality.

The result identifies the supplied tangent domain with the *literal* zero
fibre footprint.  Hence the cylinder condition supplies the product-saturation
input needed by the existing local physical-base charge theorem.
-/

namespace VPSP.P2NSRSCylindricalNormalDomain

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSProductSaturatedSubcellCharge

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- A normal-cylinder condition in an already fixed canonical COV chart.
The tangent domain is an independently specified geometric domain; its
identification with a literal zero-fibre base is derived below. -/
structure IsCylindricalNormalDomain
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d))
    (normalWindow : Set ((fderiv ℝ data.forward x).toLinearMap.range)) where
  tangentDomain : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  base_normal_mem :
    derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) ∈ normalWindow
  mem_iff : ∀ a t,
    (a, t) ∈ canonicalOwnedCoordinateSubcell data hclean x cell ↔
      a ∈ normalWindow ∧ t ∈ tangentDomain

namespace IsCylindricalNormalDomain

/-- The tangent domain of a cylindrical subcell is exactly its existing
literal physical-base footprint.  This uses the actual zero normal coordinate,
so no abstract base label is introduced. -/
theorem tangentDomain_eq_canonicalOwnedBaseFootprint
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    {x : NSRSAmbient d} {cell : Set (NSRSAmbient d)}
    {normalWindow : Set ((fderiv ℝ data.forward x).toLinearMap.range)}
    (hylinder : IsCylindricalNormalDomain data hclean x cell normalWindow) :
    hylinder.tangentDomain = canonicalOwnedBaseFootprint data hclean x cell := by
  ext t
  change t ∈ hylinder.tangentDomain ↔
    (derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x), t) ∈
      canonicalOwnedCoordinateSubcell data hclean x cell
  rw [hylinder.mem_iff]
  constructor
  · intro ht
    exact ⟨hylinder.base_normal_mem, ht⟩
  · intro ht
    exact ht.2

/-- In the fixed chart, the cylinder condition gives an exact reassembly by
the selected normal window and the derived literal base, not merely a one-way
section bound. -/
theorem canonicalOwnedCoordinateSubcell_eq_normalWindow_times_baseFootprint
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    {x : NSRSAmbient d} {cell : Set (NSRSAmbient d)}
    {normalWindow : Set ((fderiv ℝ data.forward x).toLinearMap.range)}
    (hylinder : IsCylindricalNormalDomain data hclean x cell normalWindow) :
    canonicalOwnedCoordinateSubcell data hclean x cell =
      normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean x cell := by
  ext p
  rw [hylinder.mem_iff, ← hylinder.tangentDomain_eq_canonicalOwnedBaseFootprint]
  rfl

/-- A cylindrical normal domain supplies the actual product containment needed
by the local product-envelope estimate. -/
theorem canonicalOwnedCoordinateSubcell_subset_normalWindow_times_baseFootprint
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    {x : NSRSAmbient d} {cell : Set (NSRSAmbient d)}
    {normalWindow : Set ((fderiv ℝ data.forward x).toLinearMap.range)}
    (hylinder : IsCylindricalNormalDomain data hclean x cell normalWindow) :
    canonicalOwnedCoordinateSubcell data hclean x cell ⊆
      normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean x cell := by
  rw [hylinder.canonicalOwnedCoordinateSubcell_eq_normalWindow_times_baseFootprint]

/-- Applying the existing local charge bridge after deriving its
product-saturation premise from a normal-cylinder geometry certificate. -/
theorem lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_baseFootprint_of_cylindrical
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
    (hcylinder : IsCylindricalNormalDomain data hclean (x : NSRSAmbient d)
      cell normalWindow)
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
  exact lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_baseFootprint
    data hclean howner alpha x r c hcertificate hcell hsource normalWindow hwindow
    (hcylinder.canonicalOwnedCoordinateSubcell_subset_normalWindow_times_baseFootprint)
    weight normalGaussian baseWeight henvelope hnormal hbase

end IsCylindricalNormalDomain
end

end VPSP.P2NSRSCylindricalNormalDomain

#print axioms VPSP.P2NSRSCylindricalNormalDomain.IsCylindricalNormalDomain.tangentDomain_eq_canonicalOwnedBaseFootprint
#print axioms VPSP.P2NSRSCylindricalNormalDomain.IsCylindricalNormalDomain.canonicalOwnedCoordinateSubcell_eq_normalWindow_times_baseFootprint
#print axioms VPSP.P2NSRSCylindricalNormalDomain.IsCylindricalNormalDomain.canonicalOwnedCoordinateSubcell_subset_normalWindow_times_baseFootprint
#print axioms VPSP.P2NSRSCylindricalNormalDomain.IsCylindricalNormalDomain.lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_baseFootprint_of_cylindrical
