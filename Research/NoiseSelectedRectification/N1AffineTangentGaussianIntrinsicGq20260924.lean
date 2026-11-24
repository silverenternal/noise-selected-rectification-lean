import Research.NoiseSelectedRectification.N1AffineConcreteFibrewiseFullCylinder20260924
import Research.NoiseSelectedRectification.N1AffineCoefficientDirectionMiddleware20260924

/-!
# Tangent Gaussian dominated by the literal affine intrinsic G_q density

On the horizontal affine zero fibre, the skeleton Gaussian is
`exp (-t^2/2)` and the normal Gram is exactly one.  Therefore the integrable
tangent weight `exp (-t^2)` is pointwise below the Gaussian-over-Gram
principal term, which in turn is below the complete closed-grid intrinsic
`G_q` integrand.

The same inequality is exported on every literal pair base and every encoded
ordered owner.  No constant coefficient or canonical child charge replaces
the varying intrinsic density.
-/

namespace VPSP.N1AffineTangentGaussianIntrinsicGq20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSClosedGridTaylor
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.N1AffineCramerNormalGram20260924
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924
open VPSP.N1AffineConcreteFibrewiseFullCylinder20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The literal closed-grid intrinsic density pulled back through the literal
horizontal parametrization. -/
def affineHorizontalIntrinsicGqWeight (q : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1
      (affineSheetHorizontalParam t))

theorem measurable_affineHorizontalIntrinsicGqWeight (q : ℕ) :
    Measurable (affineHorizontalIntrinsicGqWeight q) := by
  unfold affineHorizontalIntrinsicGqWeight
  exact ((measurable_closedGridDerivedIntrinsicGqIntegrand q
    affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1).comp
      affineSheetHorizontalParam_isometry.continuous.measurable).ennreal_ofReal

/-- Main pointwise producer: the integrable tangent Gaussian is dominated by
the complete literal affine intrinsic `G_q` density for every `q` and `t`. -/
theorem affineTangentGaussianEnvelope_le_affineHorizontalIntrinsicGqWeight
    (q : ℕ) (t : ℝ) :
    affineTangentGaussianEnvelope t ≤ affineHorizontalIntrinsicGqWeight q t := by
  unfold affineTangentGaussianEnvelope affineHorizontalIntrinsicGqWeight
  apply ENNReal.ofReal_le_ofReal
  have hgaussian : Real.exp (-(t ^ 2)) ≤
      affineSheetNSRSSkeleton.gaussianWeight (affineSheetHorizontalParam t) := by
    rw [affineSheet_gaussianWeight_horizontalParam]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg t]
  have hprincipal :=
    gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
      q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1
      (affineSheetHorizontalParam t) (by
        rw [affineSheetNSRSSkeleton_normalGram_eq_one]
        norm_num)
  rw [affineSheetNSRSSkeleton_normalGram_eq_one, div_one] at hprincipal
  exact hgaussian.trans hprincipal

/-- Restriction to one literal pair-owned tangent base changes no object in
the pointwise inequality. -/
theorem affineTangentGaussianEnvelope_le_intrinsicGq_on_pairBase
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) (t : ℝ)
    (_ht : t ∈ affineJointImageTangentBase A hnonescape hne p) :
    affineTangentGaussianEnvelope t ≤ affineHorizontalIntrinsicGqWeight q t :=
  affineTangentGaussianEnvelope_le_affineHorizontalIntrinsicGqWeight q t

/-- The same result on the literal pair-disjointified owner used by the
pair-indexed reassembly. -/
theorem affineTangentGaussianEnvelope_le_intrinsicGq_on_pairDisjointifiedBase
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) (t : ℝ)
    (_ht : t ∈ pairDisjointifiedTangentBase
      (affineJointImageTangentBase A hnonescape hne) p) :
    affineTangentGaussianEnvelope t ≤ affineHorizontalIntrinsicGqWeight q t :=
  affineTangentGaussianEnvelope_le_affineHorizontalIntrinsicGqWeight q t

/-- Natural encoded joint-image specialization. -/
theorem affineTangentGaussianEnvelope_le_intrinsicGq_on_encodedBase
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) (t : ℝ)
    (_ht : t ∈ affineEncodedJointImageTangentBase A hnonescape hne n) :
    affineTangentGaussianEnvelope t ≤ affineHorizontalIntrinsicGqWeight q t :=
  affineTangentGaussianEnvelope_le_affineHorizontalIntrinsicGqWeight q t

/-- Natural ordered-owner specialization used by the concrete physical-cell
family. -/
theorem affineTangentGaussianEnvelope_le_intrinsicGq_on_encodedOwner
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) (t : ℝ)
    (_ht : t ∈ disjointifyCover
      (affineEncodedJointImageTangentBase A hnonescape hne) n) :
    affineTangentGaussianEnvelope t ≤ affineHorizontalIntrinsicGqWeight q t :=
  affineTangentGaussianEnvelope_le_affineHorizontalIntrinsicGqWeight q t

/-- Integrated producer on each encoded owner.  The right side is still the
literal pulled-back intrinsic density, rather than a constant proxy. -/
theorem lintegral_affineTangentGaussianEnvelope_encodedOwner_le_intrinsicGq
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) :
    (∫⁻ t in disjointifyCover
      (affineEncodedJointImageTangentBase A hnonescape hne) n,
      affineTangentGaussianEnvelope t ∂volume) ≤
      ∫⁻ t in disjointifyCover
        (affineEncodedJointImageTangentBase A hnonescape hne) n,
        affineHorizontalIntrinsicGqWeight q t ∂volume := by
  apply setLIntegral_mono (measurable_affineHorizontalIntrinsicGqWeight q)
  intro t ht
  exact affineTangentGaussianEnvelope_le_intrinsicGq_on_encodedOwner
    q A hnonescape hne n t ht

end
end VPSP.N1AffineTangentGaussianIntrinsicGq20260924

#print axioms VPSP.N1AffineTangentGaussianIntrinsicGq20260924.affineTangentGaussianEnvelope_le_affineHorizontalIntrinsicGqWeight
#print axioms VPSP.N1AffineTangentGaussianIntrinsicGq20260924.affineTangentGaussianEnvelope_le_intrinsicGq_on_pairDisjointifiedBase
#print axioms VPSP.N1AffineTangentGaussianIntrinsicGq20260924.affineTangentGaussianEnvelope_le_intrinsicGq_on_encodedOwner
#print axioms VPSP.N1AffineTangentGaussianIntrinsicGq20260924.lintegral_affineTangentGaussianEnvelope_encodedOwner_le_intrinsicGq
