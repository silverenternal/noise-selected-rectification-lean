import Research.NoiseSelectedRectification.N1AffineDisjointifiedPositiveSquareCOV20260924
import Research.NoiseSelectedRectification.P2ProductSectionDomination

/-!
# One uniform normal constant for fibrewise affine disjointification

Ambient disjointification can delete whole normal fibres.  The viable global
design instead fixes one literal normal window and disjointifies only tangent
bases.  This file proves that every resulting coordinate cell is controlled
by the same finite normal/determinant constant.

The final handoff retains one caller-specified same-index cross-image.  It
does not mention the old canonical physical region or canonical
`sliceCharge`, and it does not infer a base-area certificate from Borelness.
-/

namespace VPSP.N1AffineUniformNormalConstant20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924
open VPSP.P2ProductSectionDomination

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The one normal window retained over every disjointified tangent base. -/
def affineUniformNormalWindow (R : ℝ) : Set ℝ := Icc (-R) R

/-- The explicit global affine coordinate is measure preserving, so its
Jacobian/determinant envelope in the product-mass calculation is exactly one.
This is a new explicit-chart object, not the determinant of a selected
strict-IFT inverse. -/
def affineExplicitGlobalDeterminantEnvelope (_a : ℝ) : ℝ≥0∞ := 1

theorem measurable_affineExplicitGlobalDeterminantEnvelope :
    Measurable affineExplicitGlobalDeterminantEnvelope :=
  measurable_const

theorem affineExplicitGlobalDeterminantEnvelope_ne_top (a : ℝ) :
    affineExplicitGlobalDeterminantEnvelope a ≠ ∞ := by
  simp [affineExplicitGlobalDeterminantEnvelope]

/-- The index-independent constant combining the explicit determinant
envelope and the normal Gaussian integral. -/
def affineUniformNormalDeterminantConstant (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * R)

theorem affineUniformNormalDeterminantConstant_lt_top (R : ℝ) :
    affineUniformNormalDeterminantConstant R < ∞ := by
  exact ENNReal.ofReal_lt_top

private theorem measurable_affineNormalEnvelope : Measurable affineNormalEnvelope := by
  unfold affineNormalEnvelope
  fun_prop

private theorem measurable_affineBaseWeight : Measurable affineBaseWeight := by
  unfold affineBaseWeight
  exact measurable_const

/-- The determinant-weighted normal envelope has the same explicit uniform
bound, since the global affine Jacobian envelope is literally one. -/
theorem lintegral_determinant_mul_affineNormalEnvelope_le_uniformConstant
    (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ a in affineUniformNormalWindow R,
      affineExplicitGlobalDeterminantEnvelope a * affineNormalEnvelope a ∂volume) ≤
        affineUniformNormalDeterminantConstant R := by
  simpa [affineUniformNormalWindow, affineExplicitGlobalDeterminantEnvelope,
    affineUniformNormalDeterminantConstant] using
      (lintegral_affineNormalEnvelope_Icc_le R hR)

/-- Every tangent-base-only disjointified cell uses the same normal window
and the same finite constant.  The index appears only in its tangent owner. -/
theorem lintegral_fibrewiseDisjointified_affineCoupledDensity_le_uniformConstant
    (R : ℝ) (hR : 0 ≤ R)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n)) (n : ℕ) :
    (∫⁻ p in fibrewiseDisjointifiedCoordinateCell
        (affineUniformNormalWindow R) base n,
      affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume)) ≤
        affineUniformNormalDeterminantConstant R *
          volume (disjointifyCover base n) := by
  calc
    (∫⁻ p in fibrewiseDisjointifiedCoordinateCell
        (affineUniformNormalWindow R) base n,
      affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume)) ≤
        (∫⁻ a in affineUniformNormalWindow R,
          affineNormalEnvelope a ∂volume) *
        (∫⁻ t in disjointifyCover base n,
          affineBaseWeight t ∂volume) := by
      exact lintegral_sectionControlled_le_productEnvelope
        (fibrewiseDisjointifiedCoordinateCell
          (affineUniformNormalWindow R) base n)
        (affineUniformNormalWindow R) (disjointifyCover base n)
        measurableSet_Icc (measurableSet_disjointifyCover base hbase n)
        (by rfl) (Function.uncurry affineCoupledDensity)
        affineNormalEnvelope affineBaseWeight
        (fun p _hp => affineCoupledDensity_le_product_envelope p.1 p.2)
        measurable_affineNormalEnvelope measurable_affineBaseWeight
    _ ≤ affineUniformNormalDeterminantConstant R *
          (∫⁻ t in disjointifyCover base n,
            affineBaseWeight t ∂volume) := by
      gcongr
      exact lintegral_affineNormalEnvelope_Icc_le R hR
    _ = affineUniformNormalDeterminantConstant R *
          volume (disjointifyCover base n) := by
      simp [affineBaseWeight]

/-- Direct same-cross-image handoff.  A literal base-area certificate for
each disjointified tangent owner gives a single normal constant valid at all
indices.  `sameCrossImage n` is not enlarged to a canonical child. -/
theorem lintegral_fibrewiseDisjointified_le_uniformConstant_mul_sameCrossImage
    (R : ℝ) (hR : 0 ≤ R)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n))
    (sameCrossImage : ℕ → Set Plane) (coefficient : ℕ → ℝ≥0∞)
    (hbaseArea : ∀ n,
      volume (disjointifyCover base n) ≤
        coefficient n * Measure.euclideanHausdorffMeasure 1 (sameCrossImage n))
    (n : ℕ) :
    (∫⁻ p in fibrewiseDisjointifiedCoordinateCell
        (affineUniformNormalWindow R) base n,
      affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume)) ≤
      affineUniformNormalDeterminantConstant R *
        (coefficient n *
          Measure.euclideanHausdorffMeasure 1 (sameCrossImage n)) := by
  exact (lintegral_fibrewiseDisjointified_affineCoupledDensity_le_uniformConstant
    R hR base hbase n).trans
      (by
        gcongr
        exact hbaseArea n)

/-- Specialization to the actual one-use child-boundary cross-images.  The
only unfilled geometric input is the exact area comparison for the new
tangent owner; no canonical-child charge is introduced. -/
theorem lintegral_fibrewiseDisjointified_le_uniformConstant_mul_affineCrossImage
    (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n))
    (coefficient : ℕ → ℝ≥0∞)
    (hbaseArea : ∀ n,
      volume (disjointifyCover base n) ≤
        coefficient n * Measure.euclideanHausdorffMeasure 1
          (affineChildBoundaryImage A hnonescape hne n))
    (n : ℕ) :
    (∫⁻ p in fibrewiseDisjointifiedCoordinateCell
        (affineUniformNormalWindow R) base n,
      affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume)) ≤
      affineUniformNormalDeterminantConstant R *
        (coefficient n * Measure.euclideanHausdorffMeasure 1
          (affineChildBoundaryImage A hnonescape hne n)) := by
  exact lintegral_fibrewiseDisjointified_le_uniformConstant_mul_sameCrossImage
    R hR base hbase (affineChildBoundaryImage A hnonescape hne)
      coefficient hbaseArea n

/-- Physical-COV handoff for a local consumer.  Once its literal physical
mass is identified with the displayed global-coordinate cell, it inherits
the uniform same-cross-image estimate without changing either cell. -/
theorem physicalMass_le_uniformConstant_mul_sameCrossImage_of_explicitCOV
    (R : ℝ) (hR : 0 ≤ R)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n))
    (sameCrossImage : ℕ → Set Plane) (coefficient : ℕ → ℝ≥0∞)
    (physicalMass : ℕ → ℝ≥0∞)
    (hCOV : ∀ n, physicalMass n =
      ∫⁻ p in fibrewiseDisjointifiedCoordinateCell
        (affineUniformNormalWindow R) base n,
        affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume))
    (hbaseArea : ∀ n,
      volume (disjointifyCover base n) ≤
        coefficient n * Measure.euclideanHausdorffMeasure 1 (sameCrossImage n))
    (n : ℕ) :
    physicalMass n ≤ affineUniformNormalDeterminantConstant R *
      (coefficient n *
        Measure.euclideanHausdorffMeasure 1 (sameCrossImage n)) := by
  rw [hCOV n]
  exact lintegral_fibrewiseDisjointified_le_uniformConstant_mul_sameCrossImage
    R hR base hbase sameCrossImage coefficient hbaseArea n

end
end VPSP.N1AffineUniformNormalConstant20260924

#print axioms VPSP.N1AffineUniformNormalConstant20260924.affineUniformNormalDeterminantConstant_lt_top
#print axioms VPSP.N1AffineUniformNormalConstant20260924.lintegral_determinant_mul_affineNormalEnvelope_le_uniformConstant
#print axioms VPSP.N1AffineUniformNormalConstant20260924.lintegral_fibrewiseDisjointified_affineCoupledDensity_le_uniformConstant
#print axioms VPSP.N1AffineUniformNormalConstant20260924.lintegral_fibrewiseDisjointified_le_uniformConstant_mul_affineCrossImage
#print axioms VPSP.N1AffineUniformNormalConstant20260924.physicalMass_le_uniformConstant_mul_sameCrossImage_of_explicitCOV
