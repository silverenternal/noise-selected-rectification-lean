import Research.NoiseSelectedRectification.N1FixedPivotReplacementSelectorBorel20260925

/-!
# Joint continuity of the fixed-pivot quantitative replacement chart

The dependent normal/range types in the canonical product equivalence are
eliminated on a fixed pivot cell by the same Cramer inverse already used for
the frozen range projector.  The resulting ambient formula is jointly
continuous and is identified pointwise with the literal replacement chart.
-/

namespace VPSP.N1FixedPivotReplacementChartContinuity20260925

open Set Topology
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2FixedPivotNormalGramContinuity
open VPSP.P2NSRSFixedPivotRangeProjection20260925
open VPSP.N1MovingCentreQuantitativeReplacementChart20260925
open VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925
open VPSP.N1FixedPivotReplacementSelectorBorel20260925

noncomputable section

set_option maxHeartbeats 2000000

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Cramer reconstruction in the ambient domain from an output vector. -/
def fixedPivotNormalPreimageValue
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) (y : NSRSAmbient m) : NSRSAmbient d :=
  ∑ i : {j : Fin m // j ∈ I},
    (∑ k : {j : Fin m // j ∈ I},
      pivotDerivativeGramInverseEntry f I i k x *
        inner ℝ (pivotDerivativeCoordinate f I k x) y) •
      pivotNormalFrame f I x i

theorem continuous_fixedPivotNormalPreimageValue
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) :
    Continuous (fun p : normalPivotCell f I × NSRSAmbient m =>
      fixedPivotNormalPreimageValue f I p.1 p.2) := by
  unfold fixedPivotNormalPreimageValue
  apply continuous_finsetSum
  intro i _
  have hc : Continuous (fun p : normalPivotCell f I × NSRSAmbient m =>
      ∑ k : {j : Fin m // j ∈ I},
        pivotDerivativeGramInverseEntry f I i k p.1 *
          inner ℝ (pivotDerivativeCoordinate f I k p.1) p.2) := by
    apply continuous_finsetSum
    intro k _
    exact ((continuous_pivotDerivativeGramInverseEntry_on_cell f hf I i k).comp
      continuous_fst).mul
        (((continuous_pivotDerivativeCoordinate f hf I k).comp continuous_fst).inner
          continuous_snd)
  exact hc.smul
    ((continuous_borelNormalFrame_on_pivot f hf I i).comp continuous_fst)

theorem fderiv_fixedPivotNormalPreimageValue
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) (y : NSRSAmbient m) :
    (fderiv ℝ f x) (fixedPivotNormalPreimageValue f I x y) =
      fixedPivotRangeProjectionValue f I x y := by
  simp [fixedPivotNormalPreimageValue, fixedPivotRangeProjectionValue,
    map_sum, map_smul, pivotDerivativeCoordinate]

theorem fixedPivotNormalPreimageValue_mem_normal
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) (y : NSRSAmbient m) :
    fixedPivotNormalPreimageValue f I x y ∈ submersionNormalSpace f x := by
  rw [← span_pivotNormalFrame_eq_submersionNormalSpace_on_cell f I x x.property]
  unfold fixedPivotNormalPreimageValue
  exact sum_mem fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, rfl⟩)

/-- The Cramer reconstruction is the literal inverse normal block used by
the canonical product equivalence. -/
theorem fixedPivotNormalPreimageValue_eq_normalInverse
    (f : NSRSAmbient d → NSRSAmbient m) (_hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) (x : normalPivotCell f I) (y : NSRSAmbient m) :
    fixedPivotNormalPreimageValue f I x y =
      ((rankSelectedNormalRestrictionEquiv f x).symm
        (derivativeRangeProjection (fderiv ℝ f x) y) :
          submersionNormalSpace f x) := by
  let n : submersionNormalSpace f x :=
    ⟨fixedPivotNormalPreimageValue f I x y,
      fixedPivotNormalPreimageValue_mem_normal f I x y⟩
  change (n : NSRSAmbient d) = _
  apply congrArg Subtype.val
  apply (rankSelectedNormalRestrictionEquiv f x).injective
  rw [(rankSelectedNormalRestrictionEquiv f x).apply_symm_apply]
  apply Subtype.ext
  have hnmap :
      ((rankSelectedNormalRestrictionEquiv f x) n : NSRSAmbient m) =
        (fderiv ℝ f x) (n : NSRSAmbient d) := by
    have h := congrArg
      (fun L : submersionNormalSpace f x →L[ℝ]
          (fderiv ℝ f x).toLinearMap.range =>
        ((L n : (fderiv ℝ f x).toLinearMap.range) : NSRSAmbient m))
      (coe_rankSelectedNormalRestrictionEquiv f x)
    change ((rankSelectedNormalRestriction f x) n : NSRSAmbient m) = _ at h
    change ((derivativeRangeProjection (fderiv ℝ f x))
      ((fderiv ℝ f x) (n : NSRSAmbient d)) : NSRSAmbient m) = _ at h
    exact h.trans (congrArg Subtype.val
      (derivativeRangeProjection_apply_eq_rangeElement
        (fderiv ℝ f x) (n : NSRSAmbient d)))
  rw [hnmap]
  change (fderiv ℝ f x) (fixedPivotNormalPreimageValue f I x y) =
    (derivativeRangeProjection (fderiv ℝ f x) y : NSRSAmbient m)
  rw [fderiv_fixedPivotNormalPreimageValue,
    fixedPivotRangeProjectionValue_eq_derivativeRangeProjection]

/-- Ambient fixed-pivot formula for the replacement chart. -/
def fixedPivotReplacementChartValue
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) (z : NSRSAmbient d) : NSRSAmbient d :=
  fixedPivotNormalPreimageValue f I x (f z) + (z - x) -
    fixedPivotNormalPreimageValue f I x ((fderiv ℝ f x) (z - x))

theorem continuous_fixedPivotReplacementChartValue
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) :
    Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      fixedPivotReplacementChartValue f I p.1 p.2) := by
  have hN := continuous_fixedPivotNormalPreimageValue f hf I
  have hDf : Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      (fderiv ℝ f p.1) (p.2 - (p.1 : NSRSAmbient d))) :=
    ((hf.continuous_fderiv one_ne_zero).comp
      (continuous_subtype_val.comp continuous_fst)).clm_apply
        (continuous_snd.sub (continuous_subtype_val.comp continuous_fst))
  have hfirst : Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      fixedPivotNormalPreimageValue f I p.1 (f p.2)) :=
    by
      have hp : Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
          (p.1, f p.2)) :=
        continuous_fst.prodMk (hf.continuous.comp continuous_snd)
      change Continuous ((fun p : normalPivotCell f I × NSRSAmbient m =>
        fixedPivotNormalPreimageValue f I p.1 p.2) ∘
          fun p : normalPivotCell f I × NSRSAmbient d => (p.1, f p.2))
      exact hN.comp hp
  have hmiddle : Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      p.2 - (p.1 : NSRSAmbient d)) :=
    continuous_snd.sub (continuous_subtype_val.comp continuous_fst)
  have hlast : Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      fixedPivotNormalPreimageValue f I p.1
        ((fderiv ℝ f p.1) (p.2 - (p.1 : NSRSAmbient d)))) :=
    by
      have hp : Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
          (p.1, (fderiv ℝ f p.1) (p.2 - (p.1 : NSRSAmbient d)))) :=
        continuous_fst.prodMk hDf
      change Continuous ((fun p : normalPivotCell f I × NSRSAmbient m =>
        fixedPivotNormalPreimageValue f I p.1 p.2) ∘
          fun p : normalPivotCell f I × NSRSAmbient d =>
            (p.1, (fderiv ℝ f p.1) (p.2 - (p.1 : NSRSAmbient d))))
      exact hN.comp hp
  unfold fixedPivotReplacementChartValue
  fun_prop

theorem coe_orthogonalKernelCoordinate_eq_sub_fixedPivotNormalPreimageValue
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) (x : normalPivotCell f I) (v : NSRSAmbient d) :
    ((orthogonalKernelCoordinate
      (fderiv ℝ (derivativeRangeResidual f x) x) v :
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
          NSRSAmbient d) =
      v - fixedPivotNormalPreimageValue f I x ((fderiv ℝ f x) v) := by
  let K := (fderiv ℝ f x).toLinearMap.ker
  let N := fixedPivotNormalPreimageValue f I x ((fderiv ℝ f x) v)
  have hNnormal : N ∈ Kᗮ := by
    exact fixedPivotNormalPreimageValue_mem_normal f I x ((fderiv ℝ f x) v)
  have hrem : v - N ∈ K := by
    change (fderiv ℝ f x) (v - N) = 0
    rw [map_sub, fderiv_fixedPivotNormalPreimageValue,
      fixedPivotRangeProjectionValue_eq_derivativeRangeProjection,
      derivativeRangeProjection_apply_eq_rangeElement]
    simp
  have hproj : (v - N : NSRSAmbient d) = K.starProjection v := by
    symm
    apply K.eq_starProjection_of_mem_of_inner_eq_zero hrem
    intro w hw
    have horth := hNnormal w hw
    simpa [N, real_inner_comm] using horth
  change (((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker).starProjection v) = _
  have hstar :
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker).starProjection =
        K.starProjection := congrArg (fun S : Submodule ℝ (NSRSAmbient d) =>
          S.starProjection) (ker_fderiv_derivativeRangeResidual_eq f hf x)
  rw [hstar]
  exact hproj.symm

/-- Pointwise identification of the literal dependent replacement chart with
the ordinary ambient Cramer formula. -/
theorem quantitativeReplacementChart_eq_fixedPivotReplacementChartValue
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (I : Finset (Fin m)) (x : normalPivotCell data.forward I)
    (z : NSRSAmbient d) :
    quantitativeReplacementChart data hclean (x : NSRSAmbient d) z =
      fixedPivotReplacementChartValue data.forward I x z := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let u := derivativeRangeResidual data.forward x z
  let t := orthogonalKernelCoordinate
    (fderiv ℝ (derivativeRangeResidual data.forward x) x) (z - x)
  let E := rankSelectedOrthogonalProductDerivativeEquiv data.forward hf x
  let n : submersionNormalSpace data.forward x :=
    (rankSelectedNormalRestrictionEquiv data.forward x).symm u
  have hu : rankSelectedNormalRestriction data.forward x n = u := by
    exact (rankSelectedNormalRestrictionEquiv data.forward x).apply_symm_apply u
  have hnormal : E.symm (u, 0) = (n : NSRSAmbient d) := by
    rw [← hu, rankSelectedOrthogonalProductChart_symm_derivative_apply_normal]
  have htangent : E.symm (0, t) = (t : NSRSAmbient d) := by
    apply E.injective
    rw [E.apply_symm_apply]
    symm
    change (rankSelectedOrthogonalProductDerivativeEquiv data.forward hf x).toContinuousLinearMap
      (t : NSRSAmbient d) = (0, t)
    rw [coe_rankSelectedOrthogonalProductDerivativeEquiv]
    exact orthogonalSubmersionChartDerivative_apply_tangent _ t
  have hn : (n : NSRSAmbient d) =
      fixedPivotNormalPreimageValue data.forward I x (data.forward z) := by
    rw [fixedPivotNormalPreimageValue_eq_normalInverse data.forward hf I x]
    rfl
  unfold quantitativeReplacementChart canonicalTargetToAmbient
  change E.symm (u, t) = _
  rw [show (u, t) = (u, 0) + (0, t) by ext <;> simp, map_add,
    hnormal, htangent, hn]
  rw [coe_orthogonalKernelCoordinate_eq_sub_fixedPivotNormalPreimageValue
    data.forward hf I x (z - x)]
  unfold fixedPivotReplacementChartValue
  abel

/-- The remaining replacement-selector producer is unconditional on every
fixed stratum/pivot piece. -/
theorem hasJointContinuousFixedPivotQuantitativeReplacementChart
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) :
    HasJointContinuousFixedPivotQuantitativeReplacementChart
      data hclean alpha I := by
  have hpivot : Continuous (fun p : StratumPivotPiece data alpha I ×
      NSRSAmbient d => (p.1.toPivot, p.2)) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun p => p.1.property.2)).prodMk continuous_snd
  have h := (continuous_fixedPivotReplacementChartValue data.forward
    (hclean.1.of_le (by norm_num)) I).comp hpivot
  exact h.congr fun p =>
    (quantitativeReplacementChart_eq_fixedPivotReplacementChartValue
      data hclean I p.1.toPivot p.2).symm

theorem measurableSet_fixedPivotFullReplacementCertificateLayer_unconditional
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) (n : ℕ) :
    MeasurableSet {x : StratumPivotPiece data alpha I |
      IsReciprocalGridQuantitativeReplacementOwnedCOVCell
        data hclean alpha x.toStratum n} :=
  measurableSet_fixedPivotFullReplacementCertificateLayer
    data hclean alpha I
      (hasJointContinuousFixedPivotQuantitativeReplacementChart
        data hclean alpha I) n

theorem measurable_fixedPivotReplacementCertificateIndex_unconditional
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) (I : Finset (Fin m)) :
    Measurable (fixedPivotReplacementCertificateIndex
      data hclean howner alpha I) :=
  measurable_fixedPivotReplacementCertificateIndex
    data hclean howner alpha I
      (hasJointContinuousFixedPivotQuantitativeReplacementChart
        data hclean alpha I)

end
end VPSP.N1FixedPivotReplacementChartContinuity20260925

#print axioms VPSP.N1FixedPivotReplacementChartContinuity20260925.continuous_fixedPivotNormalPreimageValue
#print axioms VPSP.N1FixedPivotReplacementChartContinuity20260925.fixedPivotNormalPreimageValue_eq_normalInverse
#print axioms VPSP.N1FixedPivotReplacementChartContinuity20260925.continuous_fixedPivotReplacementChartValue
#print axioms VPSP.N1FixedPivotReplacementChartContinuity20260925.coe_orthogonalKernelCoordinate_eq_sub_fixedPivotNormalPreimageValue
#print axioms VPSP.N1FixedPivotReplacementChartContinuity20260925.quantitativeReplacementChart_eq_fixedPivotReplacementChartValue
#print axioms VPSP.N1FixedPivotReplacementChartContinuity20260925.hasJointContinuousFixedPivotQuantitativeReplacementChart
#print axioms VPSP.N1FixedPivotReplacementChartContinuity20260925.measurableSet_fixedPivotFullReplacementCertificateLayer_unconditional
#print axioms VPSP.N1FixedPivotReplacementChartContinuity20260925.measurable_fixedPivotReplacementCertificateIndex_unconditional
