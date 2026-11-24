import Research.NoiseSelectedRectification.N1AffineSelectedSubsetCoordinateIdentity20260924
import Research.NoiseSelectedRectification.N1AffineVariableCorrectionNormalizedTransport20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedPhysicalInverseCOV20260924
import Research.NoiseSelectedRectification.G2_2CoordinateCellExactPreimage20260923

/-!
# Integrability inheritance for affine selected physical subcells

For the literal selected subcell

`B_S = P.cell ∩ affineAlignedPhysicalToSelectedProduct P ⁻¹' S`,

both integrability premises of the frozen-Haar inverse-COV theorem descend
from `P.cell` by set inclusion.  The physical integrand is unchanged.  The
coordinate derivative integrand is also unchanged; only its domain shrinks
from `e ⁻¹' (chart '' P.cell)` to `e ⁻¹' (chart '' B_S)`.

No measurability or set equality is inferred from integrability.  Those are
separate premises in the inverse-COV consumer.
-/

namespace VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924

open Set MeasureTheory
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2CoordinateCellExactPreimage20260923
open VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineSelectedSubsetCoordinateIdentity20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The physical Gaussian-likelihood integrability premise restricts from the
aligned cell to every literal selected subcell, with the integrand and ambient
volume unchanged. -/
theorem AffineAlignedFirstNormalTubeCell.integrableOn_physicalWeight_selectedSubset
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (S : Set (AffineAlignedSelectedProductSpace P))
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
      P.cell volume) :
    IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
      (affineAlignedPhysicalSubset P S) volume :=
  hphysical_int.mono_set (affineAlignedPhysicalSubset_subset_cell P S)

/-- The live derivative-coordinate integrability premise restricts to the
coordinate preimage of the same selected physical subcell.  This is pure
domain monotonicity: neither the local inverse, derivative equivalence,
Jacobian determinant, physical density nor measure is replaced. -/
theorem AffineAlignedFirstNormalTubeCell.integrableOn_coordinateWeight_selectedSubset
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (S : Set (AffineAlignedSelectedProductSpace P))
    (hcoordinate_int :
      let x : Plane := P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward hf x
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart
          affineSheetNSRSSkeleton.forward hf x) '' P.cell)) volume) :
    let x : Plane := P.R.A.allocation.anchored.center 0
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse
      affineSheetNSRSSkeleton.forward hf x
    let e := euclideanRankSelectedProductDerivativeEquiv
      affineSheetNSRSSkeleton.forward hf x
    IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
      ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
      (e ⁻¹' ((euclideanRankSelectedProductChart
        affineSheetNSRSSkeleton.forward hf x) ''
          affineAlignedPhysicalSubset P S)) volume := by
  dsimp only at hcoordinate_int ⊢
  apply hcoordinate_int.mono_set
  exact Set.preimage_mono
    (Set.image_mono (affineAlignedPhysicalSubset_subset_cell P S))

/-- Both exact integrability obligations needed to rerun frozen-Haar COV on
`B_S` are inherited together from the corresponding obligations on `P.cell`.
This theorem deliberately packages no measurability or COV conclusion. -/
theorem AffineAlignedFirstNormalTubeCell.selectedSubset_integrability
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (S : Set (AffineAlignedSelectedProductSpace P))
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
      P.cell volume)
    (hcoordinate_int :
      let x : Plane := P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward hf x
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart
          affineSheetNSRSSkeleton.forward hf x) '' P.cell)) volume) :
    IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
      (affineAlignedPhysicalSubset P S) volume ∧
    (let x : Plane := P.R.A.allocation.anchored.center 0
     let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
       affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
     let Xi := euclideanRankSelectedProductCoordinateLocalInverse
       affineSheetNSRSSkeleton.forward hf x
     let e := euclideanRankSelectedProductDerivativeEquiv
       affineSheetNSRSSkeleton.forward hf x
     IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
       ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
         residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
       (e ⁻¹' ((euclideanRankSelectedProductChart
         affineSheetNSRSSkeleton.forward hf x) ''
           affineAlignedPhysicalSubset P S)) volume) := by
  exact ⟨
    VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924.AffineAlignedFirstNormalTubeCell.integrableOn_physicalWeight_selectedSubset
      P prior epsilon S hphysical_int,
    VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924.AffineAlignedFirstNormalTubeCell.integrableOn_coordinateWeight_selectedSubset
      P prior epsilon S hcoordinate_int⟩

/-- The derivative-coordinate domain of a selected physical subcell is a
literal subset of its parent derivative-coordinate domain. -/
theorem affineAlignedSubset_derivativeCoordinateCell_subset
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (S : Set (AffineAlignedSelectedProductSpace P)) :
    let x : Plane := P.R.A.allocation.anchored.center 0
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let chart := euclideanRankSelectedProductChart
      affineSheetNSRSSkeleton.forward hf x
    let e := euclideanRankSelectedProductDerivativeEquiv
      affineSheetNSRSSkeleton.forward hf x
    e ⁻¹' (chart '' affineAlignedPhysicalSubset P S) ⊆
      e ⁻¹' (chart '' P.cell) := by
  dsimp only
  exact preimage_mono (image_mono (affineAlignedPhysicalSubset_subset_cell P S))

/-- The selected derivative-coordinate child is exactly the parent
coordinate cell intersected with the frozen Euclidean-to-canonical preimage
of `S`. -/
theorem affineAlignedSubset_derivativeCoordinateCell_eq_inter
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (S : Set (AffineAlignedSelectedProductSpace P)) :
    let x : Plane := P.R.A.allocation.anchored.center 0
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let chart := euclideanRankSelectedProductChart
      affineSheetNSRSSkeleton.forward hf x
    let e := euclideanRankSelectedProductDerivativeEquiv
      affineSheetNSRSSkeleton.forward hf x
    let T : Plane → AffineAlignedSelectedProductSpace P :=
      fun w => WithLp.ofLp (e w)
    e ⁻¹' (chart '' affineAlignedPhysicalSubset P S) =
      e ⁻¹' (chart '' P.cell) ∩ T ⁻¹' S := by
  dsimp only
  let x : Plane := P.R.A.allocation.anchored.center 0
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let chart := euclideanRankSelectedProductChart
    affineSheetNSRSSkeleton.forward hf x
  let e := euclideanRankSelectedProductDerivativeEquiv
    affineSheetNSRSSkeleton.forward hf x
  let T : Plane → AffineAlignedSelectedProductSpace P :=
    fun w => WithLp.ofLp (e w)
  have hchild := euclideanCoordinateCell_eq_preimage_canonicalOwnedCoordinateSubcell
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    x (affineAlignedPhysicalSubset P S)
  have hparent := euclideanCoordinateCell_eq_preimage_canonicalOwnedCoordinateSubcell
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    x P.cell
  have hcanonical :=
    canonicalOwnedCoordinateSubcell_affineAlignedPhysicalSubset P S
  calc
    e ⁻¹' (chart '' affineAlignedPhysicalSubset P S) =
        T ⁻¹' (canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility x
          (affineAlignedPhysicalSubset P S)) := by
      simpa only [x, hf, chart, e, T] using hchild
    _ = T ⁻¹' (affineAlignedSelectedProductCell P ∩ S) :=
      congrArg (fun C => T ⁻¹' C) hcanonical
    _ = T ⁻¹' affineAlignedSelectedProductCell P ∩ T ⁻¹' S := preimage_inter
    _ = e ⁻¹' (chart '' P.cell) ∩ T ⁻¹' S := by
      exact congrArg (fun C => C ∩ T ⁻¹' S)
        (by simpa only [x, hf, chart, e, T] using hparent.symm)

/-- A measurable parent derivative-coordinate cell restricts to a measurable
selected child coordinate cell. -/
theorem measurableSet_affineAlignedSubset_derivativeCoordinateCell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {S : Set (AffineAlignedSelectedProductSpace P)}
    (hS : MeasurableSet S)
    (hparent :
      let x : Plane := P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let chart := euclideanRankSelectedProductChart
        affineSheetNSRSSkeleton.forward hf x
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      MeasurableSet (e ⁻¹' (chart '' P.cell))) :
    let x : Plane := P.R.A.allocation.anchored.center 0
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let chart := euclideanRankSelectedProductChart
      affineSheetNSRSSkeleton.forward hf x
    let e := euclideanRankSelectedProductDerivativeEquiv
      affineSheetNSRSSkeleton.forward hf x
    MeasurableSet (e ⁻¹' (chart '' affineAlignedPhysicalSubset P S)) := by
  dsimp only at hparent ⊢
  rw [affineAlignedSubset_derivativeCoordinateCell_eq_inter P S]
  exact hparent.inter (hS.preimage
    ((WithLp.prod_continuous_ofLp 2 _ _).measurable.comp
      (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).continuous.measurable))

end
end VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924

#print axioms VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924.AffineAlignedFirstNormalTubeCell.integrableOn_physicalWeight_selectedSubset
#print axioms VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924.AffineAlignedFirstNormalTubeCell.integrableOn_coordinateWeight_selectedSubset
#print axioms VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924.AffineAlignedFirstNormalTubeCell.selectedSubset_integrability
#print axioms VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924.affineAlignedSubset_derivativeCoordinateCell_eq_inter
#print axioms VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924.measurableSet_affineAlignedSubset_derivativeCoordinateCell
