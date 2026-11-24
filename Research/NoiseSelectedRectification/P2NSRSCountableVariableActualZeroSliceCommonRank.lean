import Research.NoiseSelectedRectification.P2NSRSCountableVariableActualZeroSliceAreaAssembly
import Research.NoiseSelectedRectification.P2NSRSFrozenSliceKernel

/-!
# Common intrinsic dimension from a fixed-rank countable slice family

A countable family of actual zero-slice charts need not share a tangent
*space*, but in one fixed finite-dimensional ambient source its tangent
Hausdorff dimensions are forced to agree whenever the derivative range ranks
agree.  This removes the manually supplied `hdim` field from the variable-chart
physical-base assembly on a genuine fixed-rank family.
-/

namespace VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSCountableVariableActualZeroSliceAreaAssembly

noncomputable section

set_option maxHeartbeats 800000

/-- In a fixed finite-dimensional source, equal range ranks force equal kernel
ranks.  This is the finite-dimensional rank-nullity bridge used below; it
makes no claim that the kernels themselves are equal. -/
theorem finrank_ker_eq_of_finrank_range_eq
    {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (A : E →L[ℝ] F) (B : E →L[ℝ] G)
    (hrange : Module.finrank ℝ A.toLinearMap.range =
      Module.finrank ℝ B.toLinearMap.range) :
    Module.finrank ℝ A.toLinearMap.ker = Module.finrank ℝ B.toLinearMap.ker := by
  apply Nat.add_left_cancel
  calc
    Module.finrank ℝ A.toLinearMap.range + Module.finrank ℝ A.toLinearMap.ker =
        Module.finrank ℝ E := A.toLinearMap.finrank_range_add_finrank_ker
    _ = Module.finrank ℝ B.toLinearMap.range + Module.finrank ℝ B.toLinearMap.ker :=
      (B.toLinearMap.finrank_range_add_finrank_ker).symm
    _ = Module.finrank ℝ A.toLinearMap.range + Module.finrank ℝ B.toLinearMap.ker := by
      rw [hrange]

/-- A common derivative-range rank supplies the common Hausdorff dimension
required by the variable actual-zero-slice assembly.  The family may use
many strata and many tangent charts.  What remains explicit is the genuine
geometric realization of each allocated physical base by its own slice. -/
theorem exists_countable_variableActualZeroSlice_physicalBase_area_assembly_of_common_range_rank
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ i, MeasurableSet (rectangle i))
    (alpha : ℕ → ι) (x : ∀ i, data.stratum (alpha i))
    (hrange : ∀ i, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
        (x i : NSRSAmbient d)).toLinearMap.range =
      Module.finrank ℝ
        (fderiv ℝ (derivativeRangeResidual data.forward (x 0 : NSRSAmbient d))
          (x 0 : NSRSAmbient d)).toLinearMap.range) :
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
              (x i : NSRSAmbient d)).fst, t)))
          ∂(Measure.euclideanHausdorffMeasure
            (Module.finrank ℝ (fderiv ℝ
              (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
              (x i : NSRSAmbient d)).toLinearMap.ker)) := by
  apply exists_countable_variableActualZeroSlice_physicalBase_area_assembly
    data hclean howner hnonescape hne rectangle hrectangle _ alpha x
  intro i
  exact finrank_ker_eq_of_finrank_range_eq _ _ (hrange i)

end
end VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank

#print axioms VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank.finrank_ker_eq_of_finrank_range_eq
#print axioms VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank.exists_countable_variableActualZeroSlice_physicalBase_area_assembly_of_common_range_rank

namespace VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSCountableVariableActualZeroSliceAreaAssembly

noncomputable section

set_option maxHeartbeats 800000

/-- A family with one common NSR-S normal rank has one common tangent
Hausdorff dimension.  The equality uses the true derivative rank and the
rank-selected residual has the same kernel at its own base point. -/
theorem finrank_tangentKer_eq_of_common_normalRank
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hC1 : ContDiff ℝ 1 data.forward)
    (x : ℕ → NSRSAmbient d) (q : ℕ)
    (hrank : ∀ i, data.normalRank (x i) = q) (i : ℕ) :
    Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x i)) (x i)).toLinearMap.ker =
      Module.finrank ℝ
        (fderiv ℝ (derivativeRangeResidual data.forward (x 0)) (x 0)).toLinearMap.ker := by
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward hC1 (x i)]
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward hC1 (x 0)]
  apply finrank_ker_eq_of_finrank_range_eq
  change Module.finrank ℝ (fderiv ℝ data.forward (x i)).toLinearMap.range =
    Module.finrank ℝ (fderiv ℝ data.forward (x 0)).toLinearMap.range
  have hri : Module.finrank ℝ (fderiv ℝ data.forward (x i)).toLinearMap.range = q := by
    simpa only [NSRSFibreSkeleton.normalRank] using hrank i
  have hr0 : Module.finrank ℝ (fderiv ℝ data.forward (x 0)).toLinearMap.range = q := by
    simpa only [NSRSFibreSkeleton.normalRank] using hrank 0
  exact hri.trans hr0.symm

/-- Fixed normal rank removes the manually supplied common `hdim` from the
countable variable-chart actual-zero-slice assembly.  This is a genuine
countable fixed-rank specialization: slice base points may range over
arbitrary declared strata, while physical-base image realization remains an
explicit geometric premise. -/
theorem exists_countable_variableActualZeroSlice_physicalBase_area_assembly_of_common_normalRank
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
      (∀ i, canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) =
        actualZeroSlice data hclean (x i : NSRSAmbient d) '' tangentCell i) →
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
              (x i : NSRSAmbient d)).fst, t)))
          ∂(Measure.euclideanHausdorffMeasure
            (Module.finrank ℝ (fderiv ℝ
              (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
              (x i : NSRSAmbient d)).toLinearMap.ker)) := by
  apply exists_countable_variableActualZeroSlice_physicalBase_area_assembly
    data hclean howner hnonescape hne rectangle hrectangle _ alpha x
  exact fun i => finrank_tangentKer_eq_of_common_normalRank data
    (hclean.1.of_le (by norm_num)) (fun j => (x j : NSRSAmbient d)) q hrank i

end
end VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank

#print axioms VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank.finrank_tangentKer_eq_of_common_normalRank
#print axioms VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank.exists_countable_variableActualZeroSlice_physicalBase_area_assembly_of_common_normalRank

namespace VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSFrozenSliceKernel
open VPSP.P2NSRSFixedLevelSlice

noncomputable section

set_option maxHeartbeats 800000

/-- The existing owned fixed-slice rank-ball interface yields a true countable
fixed-rank family of actual slice bases.  Every sequence of tangent parameters
inside this one derived ball has the same tangent Hausdorff dimension as the
central slice.  This supplies the rank part of the common-dimension assembly
without a manually entered `hdim`; allocation/image realization is a separate
geometric obligation. -/
theorem exists_owned_inverseTangentSlice_countable_common_hdim_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : ℕ →
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
      (∀ i, u i ∈ Metric.ball
        ((rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2) r) →
      ∀ i, Module.finrank ℝ
        (fderiv ℝ (derivativeRangeResidual data.forward
          (inverseTangentSlice data hclean x (u i)))
          (inverseTangentSlice data hclean x (u i))).toLinearMap.ker =
        Module.finrank ℝ
          (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker := by
  obtain ⟨r, hr, hstable⟩ := exists_owned_forward_finrank_range_eq_base_ball
    data hclean howner alpha hx target_to_ambient
  refine ⟨r, hr, ?_⟩
  intro u hu i
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward
    (hclean.1.of_le (by norm_num)) (inverseTangentSlice data hclean x (u i))]
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward
    (hclean.1.of_le (by norm_num)) x]
  apply finrank_ker_eq_of_finrank_range_eq
  exact hstable (u i) (hu i)

end
end VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank

#print axioms VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank.exists_owned_inverseTangentSlice_countable_common_hdim_ball
