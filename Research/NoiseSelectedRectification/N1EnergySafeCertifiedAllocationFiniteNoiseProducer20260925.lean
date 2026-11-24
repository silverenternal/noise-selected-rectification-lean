import Research.NoiseSelectedRectification.N1EnergySafeIntegratedFiniteNoiseCharge20260925
import Research.NoiseSelectedRectification.N1JointEnergySafeCertifiedAllocation20260925

/-! # Energy-safe same-allocation finite-noise producer -/

namespace VPSP.N1EnergySafeCertifiedAllocationFiniteNoiseProducer20260925

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1CleanStratumBorelPivotAtlas VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925
open VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925
open VPSP.N1JointEnergySafeCertifiedAllocation20260925
open VPSP.N1EnergySafeIntegratedFiniteNoiseCharge20260925

noncomputable section
variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The exact remaining uniformity gate after the centre-energy exponential
has been removed. -/
def HasUniformEnergySafeIntegratedFiniteNoiseFactor
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (C : ℝ≥0∞) : Prop :=
  ∀ i t, t ∈ A.anchored.tangentCell i →
    energySafeIntegratedFiniteNoiseFactor hclean prior
      (A.anchored.center i : NSRSAmbient d) t ≤ C

/-- Genuine energy-safe cell geometry and one bound for the reduced factor
produce exactly the existing same-allocation consumer premise. -/
theorem hasSameAllocationFiniteNoiseCellBound_of_energySafe
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (huniform : HasUniformEnergySafeIntegratedFiniteNoiseFactor
      data hclean prior A C) :
    HasSameAllocationFiniteNoiseCellBound data hclean stratumDim A owner
      (certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon) C := by
  intro i
  unfold certifiedFiniteNoiseMass
  apply finiteNoiseCellMass_le_mul_energySafePrincipalCharge
    hclean prior stratumDim (owner i) (hgeometry.centre_owned i)
    (hgeometry.pivot i) (hgeometry.centre_mem_pivot i)
    (A.radius_pos i).le hepsilon (hgeometry.energy_safe_geometry i)
    (A.anchored.tangentCell i) (A.anchored.tangent_measurable i)
    (A.tangent_subset i)
    (actualZeroSlice_mem_owner_of_exactCells
      data hclean stratumDim A owner hexact i) C hC
    (huniform i)

end
end VPSP.N1EnergySafeCertifiedAllocationFiniteNoiseProducer20260925

#print axioms VPSP.N1EnergySafeCertifiedAllocationFiniteNoiseProducer20260925.hasSameAllocationFiniteNoiseCellBound_of_energySafe
