import Research.NoiseSelectedRectification.N1PureDimensionalTangentIntegration20260925
import Research.NoiseSelectedRectification.N1GenericFiniteNoiseIntegratedCharge20260925
import Research.NoiseSelectedRectification.N1GenericActualZeroSliceGqCharge20260925
import Research.NoiseSelectedRectification.P1ProjectedDerivativeRankChart

/-! # Literal finite-noise producer interface after pure normal integration -/
namespace VPSP.N1PureDimensionalFiniteNoiseProducer20260925

open MeasureTheory Set
open Metric
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian
open VPSP.P2LinearProductRescaling VPSP.P2FullRectangleRescaledDCT
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
open VPSP.N1GenericActualZeroSliceGqCharge20260925
open VPSP.N1PureDimensionalTangentIntegration20260925

noncomputable section
variable {d m : ℕ} {ι : Type*} [Countable ι]

def literalNormalCellMass
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) (r epsilon : ℝ)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) : ℝ≥0∞ :=
  ∫⁻ u : (fderiv ℝ data.forward x).toLinearMap.range,
    ENNReal.ofReal
      ((linearProductHaarFactor
        ((euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) x).trans
          (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        ‖rescaledRectangleIntegrand
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst r
          (closedBall
            (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).snd r)
          (actualRawResidual data hclean x)
          (actualRawMultiplier hclean prior x) epsilon (u, t)‖)

def literalPrincipalCharge
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) : ℝ≥0∞ :=
  actualZeroSlicePrincipalChargeIntegrand data hclean x t

theorem finiteNoiseCellMass_eq_literalNormalCellMass
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) (x : NSRSAmbient d)
    (r epsilon : ℝ) (cell : Set
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    finiteNoiseCellMass hclean prior stratumDim alpha x r epsilon cell =
      ∫⁻ t in cell, literalNormalCellMass hclean prior x r epsilon t
        ∂Measure.euclideanHausdorffMeasure (stratumDim alpha) := by
  simp [finiteNoiseCellMass, literalNormalCellMass]

theorem finiteNoiseCellMass_le_of_literalRestrictedNormalBound
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) (x : NSRSAmbient d)
    (r epsilon : ℝ) (cell : Set
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hcell : MeasurableSet cell) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ᵐ t ∂((Measure.euclideanHausdorffMeasure
      (stratumDim alpha)).restrict cell),
      literalNormalCellMass hclean prior x r epsilon t ≤
        C * literalPrincipalCharge data hclean x t) :
    finiteNoiseCellMass hclean prior stratumDim alpha x r epsilon cell ≤
      C * (∫⁻ t in cell, literalPrincipalCharge data hclean x t
        ∂Measure.euclideanHausdorffMeasure (stratumDim alpha)) := by
  rw [finiteNoiseCellMass_eq_literalNormalCellMass hclean prior stratumDim
    alpha x r epsilon cell]
  exact lintegral_restrict_le_const_mul cell C hC _ _ hbound

end
end VPSP.N1PureDimensionalFiniteNoiseProducer20260925

#print axioms VPSP.N1PureDimensionalFiniteNoiseProducer20260925.finiteNoiseCellMass_eq_literalNormalCellMass
#print axioms VPSP.N1PureDimensionalFiniteNoiseProducer20260925.finiteNoiseCellMass_le_of_literalRestrictedNormalBound

namespace VPSP.N1PureDimensionalFiniteNoiseProducer20260925

open MeasureTheory Set

variable {T : Type*} [MeasurableSpace T] {ν : Measure T}

/-- Convert the ambient almost-everywhere literal bound into the exact
restricted-cell premise consumed by the finite-noise producer. -/
theorem literalRestrictedBound_of_ambientBound
    (cell : Set T) (hcell : MeasurableSet cell)
    (P : T → Prop) (hP : ∀ᵐ t ∂ν, t ∈ cell → P t) :
    ∀ᵐ t ∂ν.restrict cell, P t := by
  exact (MeasureTheory.ae_restrict_iff' hcell).2 hP

end VPSP.N1PureDimensionalFiniteNoiseProducer20260925

#print axioms VPSP.N1PureDimensionalFiniteNoiseProducer20260925.literalRestrictedBound_of_ambientBound

namespace VPSP.N1PureDimensionalFiniteNoiseProducer20260925

open MeasureTheory Set

variable {T : Type*} [MeasurableSpace T] {ν : Measure T}

/-- Pointwise cell bounds are enough for the producer: measurability of the
cell supplies the ambient AE statement and the restricted-measure transfer.
-/
theorem literalRestrictedBound_of_pointwiseCellBound
    (cell : Set T) (hcell : MeasurableSet cell)
    (P : T → Prop) (hP : ∀ t ∈ cell, P t) :
    ∀ᵐ t ∂ν.restrict cell, P t := by
  apply literalRestrictedBound_of_ambientBound cell hcell P
  filter_upwards [] with t ht
  exact hP t ht

end VPSP.N1PureDimensionalFiniteNoiseProducer20260925

#print axioms VPSP.N1PureDimensionalFiniteNoiseProducer20260925.literalRestrictedBound_of_pointwiseCellBound
