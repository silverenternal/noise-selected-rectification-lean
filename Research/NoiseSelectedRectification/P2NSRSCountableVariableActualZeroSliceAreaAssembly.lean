import Research.NoiseSelectedRectification.P2NSRSAllocatedPieceZeroFibreRestriction

/-!
# Countable variable-chart physical-base area assembly

This is the countable normal-Gram assembly available without a global chart.
Each allocated physical base may be realized by an actual zero slice from its
own owned stratum and its own tangent chart.  The only geometric bridge still
required is literal equality between that physical base and the corresponding
actual-slice image.  All overlap bookkeeping is discharged by canonical
allocation before the local formulas are summed.
-/

namespace VPSP.P2NSRSCountableVariableActualZeroSliceAreaAssembly

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSActualZeroSlicePhysicalBaseArea
open VPSP.P2NSRSCountablePhysicalBaseAreaAggregation
open VPSP.P2NSRSAllocatedPieceZeroFibreRestriction

noncomputable section

/-- A countable allocated physical-base refinement has the exact sum of its
local normal-Gram areas when each physical base (rather than its ambient
normal thickening) is literally an actual zero-slice image.  The source
stratum, base point, tangent dimension, and localization radius may vary with
the piece.  Thus no common chart, common rank, or image realization of an
ambient rectangle is assumed.

The image equalities remain an explicit premise.  Current NSR-S hypotheses do
not prove them for a generic allocation family, so this is a sufficient
assembly theorem rather than a promotion of G2-1. -/
theorem exists_countable_variableActualZeroSlice_physicalBase_area_assembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ i, MeasurableSet (rectangle i))
    (n : ℕ)
    (alpha : ℕ → ι) (x : ∀ i, data.stratum (alpha i))
    (hdim : ∀ i, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
        (x i : NSRSAmbient d)).toLinearMap.ker = n) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ ∀ tangentCell : ∀ i, Set
      ((fderiv ℝ (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
        (x i : NSRSAmbient d)).toLinearMap.ker),
      (∀ i, tangentCell i ⊆ closedBall
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
          (x i : NSRSAmbient d)).snd) (r i)) →
      (∀ i, MeasurableSet (tangentCell i)) →
      (∀ i, canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) =
        actualZeroSlice data hclean (x i : NSRSAmbient d) '' tangentCell i) →
      Measure.euclideanHausdorffMeasure n
        (canonicalOwnedPhysicalBase data
          (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
            ⋃ i, rectangle i)) =
        ∑' i, ∫⁻ t in tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x i : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
              (x i : NSRSAmbient d)).fst, t)))
          ∂(Measure.euclideanHausdorffMeasure
            (Module.finrank ℝ (fderiv ℝ
              (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
              (x i : NSRSAmbient d)).toLinearMap.ker)) := by
  choose r hr hlocal using fun i =>
    exists_owned_actualZeroSlice_physicalBase_area_formula data hclean
      (x i : NSRSAmbient d) howner (alpha i) (x i).property
  refine ⟨r, hr, ?_⟩
  intro tangentCell hsub hmeas himage
  apply physicalBaseArea_eq_tsum_of_local_area_identifications
    data hclean howner hnonescape hne rectangle hrectangle
    (Measure.euclideanHausdorffMeasure _) (fun i =>
      ∫⁻ t in tangentCell i, ENNReal.ofReal
        (normalGramFactor (actualTangentMap data hclean (x i : NSRSAmbient d)
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
            (x i : NSRSAmbient d)).fst, t)))
        ∂(Measure.euclideanHausdorffMeasure _))
  intro i
  obtain ⟨hbase, harea⟩ := hlocal i (tangentCell i) (hsub i) (hmeas i)
  rw [himage i]
  rw [hbase] at harea
  simpa only [hdim i] using harea

end
end VPSP.P2NSRSCountableVariableActualZeroSliceAreaAssembly

#print axioms VPSP.P2NSRSCountableVariableActualZeroSliceAreaAssembly.exists_countable_variableActualZeroSlice_physicalBase_area_assembly

namespace VPSP.P2NSRSCountableVariableActualZeroSliceAreaAssembly

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSAllocatedPieceZeroFibreRestriction

noncomputable section

/-- The same assembly theorem expressed through the weakest geometric
realization interface: only the zero-fibre restriction of each ambient
allocated piece must be an actual-slice image.  The equality with the
canonical physical base follows internally, so no premise identifies an
ambient rectangle (which generally contains normal points) with a slice. -/
theorem exists_countable_variableActualZeroSlice_physicalBase_area_assembly_of_zeroFibre_restrictions
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ i, MeasurableSet (rectangle i))
    (n : ℕ)
    (alpha : ℕ → ι) (x : ∀ i, data.stratum (alpha i))
    (hdim : ∀ i, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
        (x i : NSRSAmbient d)).toLinearMap.ker = n) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ ∀ tangentCell : ∀ i, Set
      ((fderiv ℝ (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
        (x i : NSRSAmbient d)).toLinearMap.ker),
      (∀ i, tangentCell i ⊆ closedBall
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
          (x i : NSRSAmbient d)).snd) (r i)) →
      (∀ i, MeasurableSet (tangentCell i)) →
      (∀ i, nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ∩
        data.zeroFibre = actualZeroSlice data hclean (x i : NSRSAmbient d) '' tangentCell i) →
      Measure.euclideanHausdorffMeasure n
        (canonicalOwnedPhysicalBase data
          (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
            ⋃ i, rectangle i)) =
        ∑' i, ∫⁻ t in tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x i : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
              (x i : NSRSAmbient d)).fst, t)))
          ∂(Measure.euclideanHausdorffMeasure
            (Module.finrank ℝ (fderiv ℝ
              (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
              (x i : NSRSAmbient d)).toLinearMap.ker)) := by
  obtain ⟨r, hr, hassembly⟩ :=
    exists_countable_variableActualZeroSlice_physicalBase_area_assembly
      data hclean howner hnonescape hne rectangle hrectangle n alpha x hdim
  refine ⟨r, hr, ?_⟩
  intro tangentCell hsub hmeas hrestriction
  apply hassembly tangentCell hsub hmeas
  intro i
  rw [canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction]
  exact hrestriction i

end
end VPSP.P2NSRSCountableVariableActualZeroSliceAreaAssembly

#print axioms VPSP.P2NSRSCountableVariableActualZeroSliceAreaAssembly.exists_countable_variableActualZeroSlice_physicalBase_area_assembly_of_zeroFibre_restrictions
