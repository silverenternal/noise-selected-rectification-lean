import Research.NoiseSelectedRectification.G2_2FrozenHaarGaussianDensityMatch20260923
import Research.NoiseSelectedRectification.G2_2NormalTubeSameCellChargeBridge20260921

/-!
# Frozen-Haar coupled-density normal-tube bridge

The Haar-calibrated inverse-COV density is generally coupled in its normal
and tangent variables.  This file supplies the strongest honest use of the
normal-tube API: an envelope by an explicitly supplied product majorant gives
a same-cell slice-charge bound.  It neither derives nor assumes an equality
factorization of the pulled density.
-/
namespace VPSP.G2_2FrozenHaarCoupledNormalTube20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSCylindricalNormalDomain
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G2_2NormalTubeSameCellChargeBridge20260921
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923

noncomputable section

/-- A physical cell is controlled by its literal canonical slice whenever its
mass has the frozen-Haar coordinate representation and that *coupled*
coordinate density admits a measurable normal-times-base envelope on the
cylindrical domain.  The envelope is a genuine additional analytic hypothesis;
no normal/tangent factorization of `frozenHaarPulledProductDensity` is used. -/
theorem lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_frozenHaar_envelope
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
    (physicalWeight : NSRSAmbient d → ℝ≥0∞)
    (rho : NSRSAmbient d → ℝ≥0∞)
    (hCOV :
      ∫⁻ y in cell, physicalWeight y ∂volume =
        ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean
          (x : NSRSAmbient d) cell,
          frozenHaarPulledProductDensity
            (euclideanRankSelectedProductDerivativeEquiv data.forward
              (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) rho p ∂
            ((volume : Measure (SourceNormal data (x : NSRSAmbient d))).prod volume))
    (normalWindow : Set (SourceNormal data (x : NSRSAmbient d)))
    (hwindow : MeasurableSet normalWindow)
    (hcylinder : IsCylindricalNormalDomain data hclean (x : NSRSAmbient d)
      cell normalWindow)
    (normalEnvelope : SourceNormal data (x : NSRSAmbient d) → ℝ≥0∞)
    (baseWeight : SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (henvelope : ∀ p ∈ normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean
      (x : NSRSAmbient d) cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) rho p ≤
        normalEnvelope p.1 * baseWeight p.2)
    (hnormal : Measurable normalEnvelope) (hbase : Measurable baseWeight)
    (normalConstant : ℝ≥0∞)
    (hnormal_bound : ∫⁻ a in normalWindow, normalEnvelope a ∂volume ≤ normalConstant)
    (hbase_charge : ∫⁻ t in canonicalOwnedBaseFootprint data hclean
      (x : NSRSAmbient d) cell, baseWeight t ∂volume ≤
        sliceCharge q data hclean howner hnonescape hne stratumDim n) :
    ∫⁻ y in cell, physicalWeight y ∂volume ≤ normalConstant *
      sliceCharge q data hclean howner hnonescape hne stratumDim n := by
  exact lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_normalTube
    q data hclean howner hnonescape hne stratumDim alpha x r c hcertificate n hcell
    hsource normalWindow hwindow hcylinder physicalWeight
    (frozenHaarPulledProductDensity
      (euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) rho)
    normalEnvelope baseWeight hCOV henvelope hnormal hbase normalConstant
    hnormal_bound hbase_charge

end
end VPSP.G2_2FrozenHaarCoupledNormalTube20260923

#print axioms VPSP.G2_2FrozenHaarCoupledNormalTube20260923.lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_frozenHaar_envelope
