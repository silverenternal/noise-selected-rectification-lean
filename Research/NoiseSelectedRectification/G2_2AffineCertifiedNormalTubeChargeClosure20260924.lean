import Research.NoiseSelectedRectification.G2_2FrozenHaarCoupledNormalTube20260923
import Research.NoiseSelectedRectification.G2_2AffineSameCrossImageAreaCertificate20260924

/-!
# Affine certified normal-tube to same-child charge closure

The affine area route now produces a certificate for the literal selected
base footprint and the literal cross-index `(i,k)`.  This atom inserts that
certificate into the existing frozen-Haar normal-tube consumer.  Consequently
the caller no longer supplies the formerly separate base-integral-to-charge
inequality.

The ambient inverse-COV equality, cylinder, product envelope, and normal
integral bound remain explicit.  Thus this is the exact next middleware edge;
it does not identify a raw global density with the selected live density and
does not claim a posterior-tail theorem.
-/

namespace VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSCylindricalNormalDomain VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2FrozenHaarCoupledNormalTube20260923
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The anchored centre, retyped as the unique affine stratum. -/
def affineAnchoredStratumCenter
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) : affineSheetPlaneStratum () :=
  ⟨(A.allocation.anchored.center i : Plane), by
    rw [← affineSheetNSRSSkeleton_zeroFibre]
    exact (A.allocation.anchored.center i).property⟩

/-- A retained same-cross area certificate discharges the complete base-charge
premise of the frozen-Haar normal-tube theorem.  Every map, cell, centre, and
index in the conclusion is literally the one occurring in the hypotheses. -/
theorem lintegral_cell_le_normalConstant_mul_sameCanonical_sliceCharge_of_areaCertificate
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (coeff : ℕ → ℝ≥0∞)
    (hfloor : ∀ i, ∀ z ∈ A.allocation.floorDomain i, coeff i ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z))
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (i k : ℕ) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility ()
      (affineAnchoredStratumCenter A i) r c)
    {cell : Set Plane} (hcell : MeasurableSet cell)
    (hsource : cell ⊆ localCOVCellSource
      (affineAnchoredStratumCenter A i : Plane) r)
    (physicalWeight rho : Plane → ℝ≥0∞)
    (hCOV :
      ∫⁻ y in cell, physicalWeight y ∂volume =
        ∫⁻ p in canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (affineAnchoredStratumCenter A i : Plane) cell,
          frozenHaarPulledProductDensity
            (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
              (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
              (affineAnchoredStratumCenter A i : Plane)) rho p ∂
            ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
              (affineAnchoredStratumCenter A i : Plane))).prod volume))
    (normalWindow : Set (SourceNormal affineSheetNSRSSkeleton
      (affineAnchoredStratumCenter A i : Plane)))
    (hwindow : MeasurableSet normalWindow)
    (hcylinder : IsCylindricalNormalDomain affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (affineAnchoredStratumCenter A i : Plane) cell normalWindow)
    (normalEnvelope : SourceNormal affineSheetNSRSSkeleton
      (affineAnchoredStratumCenter A i : Plane) → ℝ≥0∞)
    (baseWeight : SourceTangent affineSheetNSRSSkeleton
      (affineAnchoredStratumCenter A i : Plane) → ℝ≥0∞)
    (henvelope : ∀ p ∈ normalWindow ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (affineAnchoredStratumCenter A i : Plane) cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (affineAnchoredStratumCenter A i : Plane)) rho p ≤
        normalEnvelope p.1 * baseWeight p.2)
    (hnormal : Measurable normalEnvelope) (hbase : Measurable baseWeight)
    (normalConstant : ℝ≥0∞)
    (hnormal_bound : ∫⁻ a in normalWindow, normalEnvelope a ∂volume ≤ normalConstant)
    (hweight : ∀ t ∈ affineBaseFootprint A cell i, baseWeight t ≤ coeff i)
    (areaCertificate : AffineSameCrossImageAreaCertificate A hnonescape hne cell i k) :
    ∫⁻ y in cell, physicalWeight y ∂volume ≤ normalConstant *
      sliceCharge q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
        affineSheetStratumDim k := by
  apply lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_frozenHaar_envelope
    q affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
    affineSheetStratumDim () (affineAnchoredStratumCenter A i) r c hcertificate k
    hcell hsource physicalWeight rho hCOV normalWindow hwindow hcylinder
    normalEnvelope baseWeight henvelope hnormal hbase normalConstant hnormal_bound
  exact lintegral_affineBaseFootprint_le_sameCanonical_sliceCharge_of_certificate
    q A coeff hfloor hnonescape hne cell i k baseWeight hweight areaCertificate

end
end VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924

#print axioms VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924.lintegral_cell_le_normalConstant_mul_sameCanonical_sliceCharge_of_areaCertificate
