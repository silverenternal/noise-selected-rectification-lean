import Research.NoiseSelectedRectification.P2NSRSNormalGramBase
import Research.NoiseSelectedRectification.P2NSRSNormalInverseVolume
import Research.NoiseSelectedRectification.P2NSRSSourceLocalNormalSectionEstimate

/-!
# Rank-selected normal×tangent product/Hausdorff calibration

At a fixed clean-stratum base, the rank-selected normal derivative transports
normal Lebesgue volume to intrinsic Hausdorff measure with the stored normal
Gram factor.  Tensoring this exact one-factor identity with the literal
Lebesgue volume of a tangent rectangle gives the precise raw
normal×tangent-product calibration used by G2-2.

This is a **linear, rectangular** statement.  It does not identify the image
of a nonlinear COV cell with a rectangle, and it does not promote the
normal Hausdorff factor to an arbitrary nonlinear product disintegration.
-/

namespace VPSP.G2_2NormalTangentProductHausdorffCalibration20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1CleanStratumLocalGeometry VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSNormalGramBase VPSP.P2NSRSSourceLocalNormalSectionEstimate

noncomputable section

/-- The exact fixed-base calibration for a normal rectangle times a tangent
rectangle.  The left side uses the intrinsic Hausdorff volume of the image of
one normal set and the raw tangent Lebesgue volume; the right side is the
literal product volume on `submersionNormalSpace × SourceTangent`, multiplied by the
normal Gram. -/
theorem normalHausdorff_mul_tangentVolume_eq_normalGram_mul_productVolume_rectangle
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (x : NSRSAmbient d)
    (s : Set (submersionNormalSpace data.forward x)) (t : Set (SourceTangent data x)) :
    Measure.euclideanHausdorffMeasure (Module.finrank ℝ (submersionNormalSpace data.forward x))
        (rankSelectedNormalRestriction data.forward x '' s) *
      volume t =
      ENNReal.ofReal (data.normalGram x) *
        (volume.prod volume : Measure (submersionNormalSpace data.forward x × SourceTangent data x))
          (s ×ˢ t) := by
  rw [euclideanHausdorffMeasure_image_eq_normalGramFactor_mul_volume]
  rw [normalGramFactor_rankSelectedNormalRestriction_eq]
  rw [← normalGram_eq_trueNormalGram data x]
  rw [Measure.prod_prod]
  rw [mul_assoc]

/-- The same calibration written using the product-space `volume`.  This is
exactly the measure which `Measure.volume_eq_prod` supplies to the G2-2
normal×tangent Fubini interface. -/
theorem normalHausdorff_mul_tangentVolume_eq_normalGram_mul_rawProductVolume_rectangle
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (x : NSRSAmbient d)
    (s : Set (submersionNormalSpace data.forward x)) (t : Set (SourceTangent data x)) :
    Measure.euclideanHausdorffMeasure (Module.finrank ℝ (submersionNormalSpace data.forward x))
        (rankSelectedNormalRestriction data.forward x '' s) *
      volume t =
      ENNReal.ofReal (data.normalGram x) *
        (volume : Measure (submersionNormalSpace data.forward x × SourceTangent data x)) (s ×ˢ t) := by
  rw [Measure.volume_eq_prod]
  exact normalHausdorff_mul_tangentVolume_eq_normalGram_mul_productVolume_rectangle
    data x s t

/-- Conversely, the literal `SourceNormal × SourceTangent` product measure
is calibrated to the Hausdorff volume of the intrinsic normal preimage by the
reciprocal Gram.  This is the direction relevant when a residual-normal
coordinate is integrated first and then pulled back to the intrinsic normal
space. -/
theorem intrinsicNormalPreimageHausdorff_mul_tangentVolume_eq_reciprocal_normalGram_mul_sourceProductVolume_rectangle
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (s : Set (SourceNormal data x)) (t : Set (SourceTangent data x)) :
    Measure.euclideanHausdorffMeasure (Module.finrank ℝ (SourceNormal data x))
        ((rankSelectedNormalRestrictionEquiv data.forward x).symm '' s) *
      volume t =
      ENNReal.ofReal ((data.normalGram x)⁻¹) *
        (volume.prod volume : Measure (SourceNormal data x × SourceTangent data x))
          (s ×ˢ t) := by
  rw [P2NSRSNormalInverseVolume.euclideanHausdorffMeasure_image_rankSelectedNormalInverse_eq_reciprocal_normalGram
    data alpha hx s]
  rw [Measure.prod_prod, mul_assoc]

end
end VPSP.G2_2NormalTangentProductHausdorffCalibration20260923

#print axioms VPSP.G2_2NormalTangentProductHausdorffCalibration20260923.normalHausdorff_mul_tangentVolume_eq_normalGram_mul_productVolume_rectangle
#print axioms VPSP.G2_2NormalTangentProductHausdorffCalibration20260923.normalHausdorff_mul_tangentVolume_eq_normalGram_mul_rawProductVolume_rectangle

#print axioms VPSP.G2_2NormalTangentProductHausdorffCalibration20260923.intrinsicNormalPreimageHausdorff_mul_tangentVolume_eq_reciprocal_normalGram_mul_sourceProductVolume_rectangle
