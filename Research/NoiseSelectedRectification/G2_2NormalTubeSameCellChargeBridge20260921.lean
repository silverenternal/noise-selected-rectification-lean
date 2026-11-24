import Research.NoiseSelectedRectification.P2NSRSCylindricalNormalDomain
import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# G2-2 one-cell normal-tube to literal slice-charge bridge

The existing square COV theorem and the refined zero-fibre area route do not,
by themselves, compare an ambient allocated-cell integral with its own
literal slice charge.  This file packages the exact additional links needed
for that comparison and proves their consequence.  In particular, the
ambient-to-product COV equality, cylindrical normal domain, product envelope,
and base-footprint-to-slice-charge comparison remain separately visible.
-/

namespace VPSP.G2_2NormalTubeSameCellChargeBridge20260921

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSCylindricalNormalDomain
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalSliceCharge

noncomputable section

/-- A single ambient COV cell is chargeable to its own literal canonical
zero-slice once its *actual* ambient mass has been transported to the frozen
normal/tangent coordinate cell, that coordinate cell is cylindrical, and the
normal and base factors are bounded by one normal constant and the literal
slice charge.  These are the minimal links not supplied by the current NSR-S
allocation API. -/
theorem lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_normalTube
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    (n : ℕ) {cell : Set (NSRSAmbient d)} (hcell : MeasurableSet cell)
    (hsource : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r)
    {mu : Measure (SourceNormal data (x : NSRSAmbient d))}
    {nu : Measure (SourceTangent data (x : NSRSAmbient d))}
    [SFinite mu] [SFinite nu]
    (normalWindow : Set (SourceNormal data (x : NSRSAmbient d)))
    (hwindow : MeasurableSet normalWindow)
    (hcylinder : IsCylindricalNormalDomain data hclean (x : NSRSAmbient d)
      cell normalWindow)
    (physicalWeight : NSRSAmbient d → ℝ≥0∞)
    (coordinateWeight : SourceNormal data (x : NSRSAmbient d) ×
      SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (normalGaussian : SourceNormal data (x : NSRSAmbient d) → ℝ≥0∞)
    (baseWeight : SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (hCOV :
      ∫⁻ y in cell, physicalWeight y ∂volume =
        ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean
          (x : NSRSAmbient d) cell, coordinateWeight p ∂(mu.prod nu))
    (henvelope : ∀ p ∈ normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean
      (x : NSRSAmbient d) cell,
      coordinateWeight p ≤ normalGaussian p.1 * baseWeight p.2)
    (hnormal : Measurable normalGaussian) (hbase : Measurable baseWeight)
    (normalConstant : ℝ≥0∞)
    (hnormal_bound : ∫⁻ a in normalWindow, normalGaussian a ∂mu ≤ normalConstant)
    (hbase_charge : ∫⁻ t in canonicalOwnedBaseFootprint data hclean
      (x : NSRSAmbient d) cell, baseWeight t ∂nu ≤
        sliceCharge q data hclean howner hnonescape hne stratumDim n) :
    ∫⁻ y in cell, physicalWeight y ∂volume ≤ normalConstant *
      sliceCharge q data hclean howner hnonescape hne stratumDim n := by
  rw [hCOV]
  calc
    ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean
        (x : NSRSAmbient d) cell, coordinateWeight p ∂(mu.prod nu) ≤
      (∫⁻ a in normalWindow, normalGaussian a ∂mu) *
        (∫⁻ t in canonicalOwnedBaseFootprint data hclean
          (x : NSRSAmbient d) cell, baseWeight t ∂nu) :=
      VPSP.P2NSRSCylindricalNormalDomain.IsCylindricalNormalDomain.lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_baseFootprint_of_cylindrical
          data hclean howner alpha x r c hcertificate hcell hsource normalWindow hwindow
          hcylinder coordinateWeight normalGaussian baseWeight henvelope hnormal hbase
    _ ≤ normalConstant * sliceCharge q data hclean howner hnonescape hne stratumDim n :=
      mul_le_mul hnormal_bound hbase_charge bot_le bot_le

end
end VPSP.G2_2NormalTubeSameCellChargeBridge20260921

#print axioms VPSP.G2_2NormalTubeSameCellChargeBridge20260921.lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_normalTube
