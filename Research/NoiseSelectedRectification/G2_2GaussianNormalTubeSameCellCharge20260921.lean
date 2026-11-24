import Research.NoiseSelectedRectification.G2_2NormalTubeSameCellChargeBridge20260921
import Research.NoiseSelectedRectification.P2NSRSGaussianCellDomination

/-!
# Gaussian residual cell to literal slice charge through a normal tube

Gaussian likelihood domination removes the residual factor before the
normal-tube/COV step.  Thus the local COV equality is required only for the
ambient Gaussian prior weight, while cylindrical geometry and the base-charge
comparison remain explicit.
-/

namespace VPSP.G2_2GaussianNormalTubeSameCellCharge20260921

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
open VPSP.P2NSRSGaussianCellDomination VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2NormalTubeSameCellChargeBridge20260921

noncomputable section

/-- A positive-noise Gaussian residual mass on one ambient cell is charged to
that cell's own literal canonical slice whenever the unattenuated Gaussian
prior weight has the normal-tube COV/base-charge certificate.  Compared with
the generic normal-tube theorem, no COV identity for the residual likelihood
is assumed. -/
theorem lintegral_gaussianResidual_cell_le_normalConstant_mul_canonicalSliceCharge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (c : ℝ) (hc : 0 ≤ c)
    (alpha : ι) (x : data.stratum alpha) (r : ℝ)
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
    (coordinateWeight : SourceNormal data (x : NSRSAmbient d) ×
      SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (normalGaussian : SourceNormal data (x : NSRSAmbient d) → ℝ≥0∞)
    (baseWeight : SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (hCOV :
      ∫⁻ y in cell, ENNReal.ofReal (c * data.gaussianWeight y) ∂volume =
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
    (∫⁻ y in cell, ENNReal.ofReal
      (c * data.gaussianWeight y * residualGaussianLikelihood data epsilon y) ∂volume) ≤
      normalConstant * sliceCharge q data hclean howner hnonescape hne stratumDim n := by
  calc
    (∫⁻ y in cell, ENNReal.ofReal
        (c * data.gaussianWeight y * residualGaussianLikelihood data epsilon y) ∂volume) ≤
        ∫⁻ y in cell, ENNReal.ofReal (c * data.gaussianWeight y) ∂volume :=
      lintegral_gaussianWeighted_residual_le_weight hclean hepsilon c hc cell hcell
    _ ≤ normalConstant * sliceCharge q data hclean howner hnonescape hne stratumDim n :=
      lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_normalTube
        q data hclean howner hnonescape hne stratumDim alpha x r c hcertificate n hcell
        hsource normalWindow hwindow hcylinder
        (fun y => ENNReal.ofReal (c * data.gaussianWeight y)) coordinateWeight
        normalGaussian baseWeight hCOV henvelope hnormal hbase normalConstant
        hnormal_bound hbase_charge

end
end VPSP.G2_2GaussianNormalTubeSameCellCharge20260921

#print axioms VPSP.G2_2GaussianNormalTubeSameCellCharge20260921.lintegral_gaussianResidual_cell_le_normalConstant_mul_canonicalSliceCharge
