import Research.NoiseSelectedRectification.G1_2AllocatedForwardSliceForcesFibrePurity20260921
import Research.NoiseSelectedRectification.P2NSRSCountableVariableActualZeroSliceCommonRank

/-!
# Countable composition from allocated local-section certificates

A certified countable family of two-sided allocated local slice realizations
now feeds the variable-chart, common-normal-rank G2-1 assembly without a
caller-supplied physical-base/image equality or a separate fibre-purity
premise.  The latter is derived locally from the forward slice realization.
The allocation itself still supplies neither forward nor reverse realization.
-/

namespace VPSP.G2_1CountableLocalSectionCertificateComposition20260921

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
open VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank
open VPSP.G1_2AllocatedForwardSliceForcesFibrePurity20260921

noncomputable section

/-- Fixed normal rank and a countable two-sided local-section family give the
exact physical-base area sum.  The theorem derives both
`piece ⊆ zeroFibre` and `canonicalOwnedPhysicalBase piece = slice image`;
the remaining hypotheses are precisely Borel cells, local boundedness, and
the two geometric slice inclusions. -/
theorem exists_countable_commonNormalRank_area_assembly_of_two_sided_local_sections
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ i, MeasurableSet (rectangle i))
    (alpha : ℕ → ι) (x : ∀ i, data.stratum (alpha i))
    (q : ℕ) (hrank : ∀ i, data.normalRank (x i : NSRSAmbient d) = q) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ ∀ tangentCell : ∀ i, Set
      ((fderiv ℝ (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
        (x i : NSRSAmbient d)).toLinearMap.ker),
      (∀ i, tangentCell i ⊆ closedBall
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
          (x i : NSRSAmbient d)).snd) (r i)) →
      (∀ i, MeasurableSet (tangentCell i)) →
      (∀ i, nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ⊆
        actualZeroSlice data hclean (x i : NSRSAmbient d) '' tangentCell i) →
      (∀ i, actualZeroSlice data hclean (x i : NSRSAmbient d) '' tangentCell i ⊆
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) →
      Measure.euclideanHausdorffMeasure
        (Module.finrank ℝ (fderiv ℝ
          (derivativeRangeResidual data.forward (x 0 : NSRSAmbient d))
          (x 0 : NSRSAmbient d)).toLinearMap.ker)
        (canonicalOwnedPhysicalBase data
          (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
            ⋃ i, rectangle i)) =
        ∑' i, ∫⁻ t in tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x i : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
              (x i : NSRSAmbient d)).fst, t))) ∂
          (Measure.euclideanHausdorffMeasure
            (Module.finrank ℝ (fderiv ℝ
              (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
              (x i : NSRSAmbient d)).toLinearMap.ker)) := by
  obtain ⟨r, hr, hassembly⟩ :=
    exists_countable_variableActualZeroSlice_physicalBase_area_assembly_of_common_normalRank
      data hclean howner hnonescape hne rectangle hrectangle alpha x q hrank
  choose rho hrho hpure using fun i =>
    exists_owned_forward_slice_realization_forces_allocated_fibre_purity
      data hclean howner hnonescape hne (alpha i) (x i) rectangle i
  let rmin : ℕ → ℝ := fun i => min (r i) (rho i)
  have hrmin : ∀ i, 0 < rmin i := fun i => lt_min (hr i) (hrho i)
  refine ⟨rmin, hrmin, ?_⟩
  intro tangentCell hbound hmeas hforward hbackward
  apply hassembly tangentCell
  · intro i
    exact (hbound i).trans (closedBall_subset_closedBall (min_le_left _ _))
  · exact hmeas
  · intro i
    have hboundrho : tangentCell i ⊆ closedBall
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
          (x i : NSRSAmbient d)).snd) (rho i) :=
      (hbound i).trans (closedBall_subset_closedBall (min_le_right _ _))
    have hfibre := hpure i (tangentCell i) hboundrho (hmeas i) (hforward i)
    rw [canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction]
    rw [inter_eq_left.mpr hfibre]
    exact Set.Subset.antisymm (hforward i) (hbackward i)

end
end VPSP.G2_1CountableLocalSectionCertificateComposition20260921

#print axioms VPSP.G2_1CountableLocalSectionCertificateComposition20260921.exists_countable_commonNormalRank_area_assembly_of_two_sided_local_sections
