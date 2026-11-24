import Research.NoiseSelectedRectification.N2SelectedCellGapGeometry20260926
import Research.NoiseSelectedRectification.N1N2PromotedFiniteNoiseGqCharge20260927

/-! The original selected physical cell has a finite product-coordinate
rectangle, but the resulting coverage radius is not certified to lie inside
N1's energy-safe inverse rectangle. A zero-residual remainder rules out a
positive energy-gap replacement when the zero section escapes a local ball. -/

namespace VPSP.N1N2SameAllocationRectangleIncidenceGap20260927

open Set Metric MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2LinearProductRescaling
open VPSP.P2NSRSLocalCOVCell
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N1N2PromotedFiniteNoiseGqCharge20260927

noncomputable section

/-- Every actual selected cell fits in some finite coordinate rectangle
around its original canonical base. The rectangle is a coverage statement;
its radius is not asserted to satisfy the N1 energy-safe geometry. -/
theorem exists_selectedCell_finiteCoordinateRectangle
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    ∃ R : ℝ, 0 < R ∧
      ∀ z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i,
        let q := e (localCOVCellChart data hclean x
          (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne i) z)
        q.fst ∈ closedBall p0.fst R ∧ q.snd ∈ closedBall p0.snd R := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let S := selectedCellChartImage data hclean howner hnonescape hne i
  have hSbounded := isBounded_selectedCellChartImage data hclean howner hnonescape hne i
  have hScompact : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hSbounded.closure
  have hQbounded : Bornology.IsBounded (e '' S) :=
    ((hScompact.image e.continuous).isBounded).subset (image_mono subset_closure)
  obtain ⟨R0, hR0⟩ := hQbounded.subset_closedBall p0
  let R := max R0 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨R, hR, ?_⟩
  intro z hz
  let q := e (localCOVCellChart data hclean x
    (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne i) z)
  have hq : q ∈ e '' S := by
    refine ⟨localCOVCellChart data hclean x
      (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne i) z,
      ?_, rfl⟩
    exact ⟨z, hz, rfl⟩
  have hqR : q ∈ closedBall p0 R :=
    closedBall_subset_closedBall (le_max_left _ _) (hR0 hq)
  exact ⟨mem_closedBall.mpr ((WithLp.dist_fst_le q p0).trans (mem_closedBall.mp hqR)),
    mem_closedBall.mpr ((WithLp.dist_snd_le q p0).trans (mem_closedBall.mp hqR))⟩

/-- The `hbase` containment required by the existing whole-cell curved-image
weighted-majorant theorem is automatic for some finite tangent ball on the
same selected allocation. Its separate off-fibre density envelope remains
an explicit premise there. -/
theorem exists_selectedCell_wholeImage_tangentBase
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    ∃ R : ℝ, 0 < R ∧
      L '' selectedCellChartImage data hclean howner hnonescape hne i ⊆
        Set.univ ×ˢ closedBall p0.snd R := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  obtain ⟨R, hR, hrect⟩ :=
    exists_selectedCell_finiteCoordinateRectangle data hclean howner hnonescape hne i
  refine ⟨R, hR, ?_⟩
  rintro p ⟨w, hw, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨Set.mem_univ _, ?_⟩
  have h := (hrect z hz).2
  simpa only [L, e, ContinuousLinearEquiv.trans_apply,
    WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_snd] using h

/-- An actual selected zero-section coordinate beyond a proposed local
tangent radius refutes whole-image incidence in that radius, even before
any finite-noise Jacobian or Gaussian comparison is considered. -/
theorem no_full_selectedChartImage_tangentIncidence_of_zeroSection_escape
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ) (r : ℝ)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker)
    (ht : t ∈ selectedZeroNormalSection data hclean howner hnonescape hne i)
    (hout : t ∉ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).snd r) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    ¬ ∀ w ∈ selectedCellChartImage data hclean howner hnonescape hne i,
      (e w).snd ∈ closedBall p0.snd r := by
  dsimp only
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  have ht' : WithLp.toLp 2 (p0.fst, t) ∈
      e '' selectedCellChartImage data hclean howner hnonescape hne i := by
    exact ht
  obtain ⟨w, hw, hq⟩ := ht'
  intro hall
  have hwball := hall w hw
  have htball : t ∈ closedBall p0.snd r := by
    change (e w).snd ∈ closedBall p0.snd r at hwball
    rw [hq] at hwball
    simpa only [WithLp.toLp_snd] using hwball
  exact hout htball

/-- If the selected zero section reaches beyond the local tangent ball,
the same original cell has a zero-residual point outside that local slice.
Consequently no positive residual gap can control the remainder. -/
theorem no_positive_residualGap_on_selectedCell_remainder
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ) (r : ℝ)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker)
    (ht : t ∈ selectedZeroNormalSection data hclean howner hnonescape hne i)
    (hout : t ∉ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).snd r) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, u))
    ¬ ∃ delta : ℝ, 0 < delta ∧
      ∀ z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i \
        f '' (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
          closedBall p0.snd r),
        delta ≤ ‖data.residual z‖ := by
  dsimp only
  obtain ⟨z, hz, houtz, hzero⟩ :=
    promoted_compact_tangent_remainder_contains_zero
      data hclean howner hnonescape hne i r t ht hout
  rintro ⟨delta, hdelta, hgap⟩
  have hbound := hgap z ⟨hz.1, houtz⟩
  rw [hzero, norm_zero] at hbound
  linarith

end
end VPSP.N1N2SameAllocationRectangleIncidenceGap20260927

#print axioms VPSP.N1N2SameAllocationRectangleIncidenceGap20260927.exists_selectedCell_finiteCoordinateRectangle
#print axioms VPSP.N1N2SameAllocationRectangleIncidenceGap20260927.exists_selectedCell_wholeImage_tangentBase
#print axioms VPSP.N1N2SameAllocationRectangleIncidenceGap20260927.no_full_selectedChartImage_tangentIncidence_of_zeroSection_escape
#print axioms VPSP.N1N2SameAllocationRectangleIncidenceGap20260927.no_positive_residualGap_on_selectedCell_remainder
