import Research.NoiseSelectedRectification.N2SelectedCellLocalTangentArea20260926
import Research.NoiseSelectedRectification.P2FixedChartAreaFormula

/-! The area formula on the entire *actual* selected zero-normal section.
The selected inverse's differentiability and the derivative injection are
derived on the whole section from the selected chart and determinant floor. -/

namespace VPSP.N2SelectedCellGlobalZeroNormalArea20260926

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellProjectedGaussian20260926
open VPSP.N2SelectedCellZeroNormalTrace20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSLocalCOVCell
open VPSP.N2SelectedCellLocalTangentArea20260926
open VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926
open VPSP.P2FixedChartAreaFormula

noncomputable section

/-- The whole zero-normal section cut out of the literal selected image. -/
def selectedZeroNormalSection
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    Set (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker :=
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  {t | WithLp.toLp 2 (p0.fst, t) ∈
    e '' selectedCellChartImage data hclean howner hnonescape hne n}

theorem measurableSet_selectedZeroNormalSection
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (selectedZeroNormalSection data hclean howner hnonescape hne n) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  have hS : MeasurableSet (selectedCellChartImage data hclean howner hnonescape hne n) :=
    measurableSet_nearLevelCanonicalAllocatedCell_chart_image
      data hclean howner hnonescape hne n
  have heS : MeasurableSet (e '' selectedCellChartImage data hclean howner hnonescape hne n) :=
    e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  have hins : Continuous (fun t :
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker =>
        WithLp.toLp 2 (p0.fst, t)) := by fun_prop
  exact heS.preimage hins.measurable

/-- The inverse image of the whole selected zero-normal section is exactly
the literal zero fibre inside the allocated physical cell. -/
theorem selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    (fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
      (WithLp.toLp 2 (p0.fst, t))) ''
      selectedZeroNormalSection data hclean howner hnonescape hne n =
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩ data.zeroFibre := by
  dsimp only
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let S := selectedCellChartImage data hclean howner hnonescape hne n
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  have hbase : p0.fst = derivativeRangeProjection (fderiv ℝ data.forward x) data.target := by
    have hx : data.forward x = data.target :=
      forward_eq_target_of_mem_stratum data
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n).property
    change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
    rw [hx]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    change WithLp.toLp 2 (p0.fst, t) ∈ e '' S at ht
    obtain ⟨w, hw, hq⟩ := ht
    have hψ : selectedCellEuclideanInverse data hclean howner hnonescape hne n
        (WithLp.toLp 2 (p0.fst, t)) = ψ w := by
      rw [← hq]
      change ψ (e.symm (e w)) = ψ w
      rw [e.symm_apply_apply]
    change selectedCellEuclideanInverse data hclean howner hnonescape hne n
      (WithLp.toLp 2 (p0.fst, t)) ∈
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩ data.zeroFibre
    rw [hψ]
    have hcell : ψ w ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
      rw [← selectedCellPhysicalInverse_image_eq_cell data hclean howner hnonescape hne n]
      exact ⟨w, hw, rfl⟩
    have hcoord : (e w).fst = derivativeRangeProjection
        (fderiv ℝ data.forward x) data.target := by
      rw [← hbase]
      simpa only [WithLp.toLp_fst] using congrArg (fun q => q.fst) hq
    have hzero := (selectedCell_forward_eq_target_iff_zeroNormalCoordinate
      data hclean howner hnonescape hne n w hw).mpr hcoord
    exact ⟨hcell, sub_eq_zero.mpr hzero⟩
  · rintro ⟨hcell, hzero⟩
    obtain ⟨w, hw, hψ⟩ : ∃ w ∈ S, ψ w = z := by
      have hcell' := hcell
      rw [← selectedCellPhysicalInverse_image_eq_cell data hclean howner hnonescape hne n] at hcell'
      exact hcell'
    have hforward : data.forward (ψ w) = data.target := by
      rw [hψ]
      exact sub_eq_zero.mp hzero
    have hcoord := (selectedCell_forward_eq_target_iff_zeroNormalCoordinate
      data hclean howner hnonescape hne n w hw).mp hforward
    have hq : WithLp.toLp 2 (p0.fst, (e w).snd) = e w := by
      have hpair : (p0.fst, (e w).snd) = WithLp.ofLp (e w) :=
        Prod.ext (hbase.trans hcoord.symm) rfl
      rw [hpair, WithLp.toLp_ofLp]
    refine ⟨(e w).snd, ?_, ?_⟩
    · change WithLp.toLp 2 (p0.fst, (e w).snd) ∈ e '' S
      rw [hq]
      exact ⟨w, hw, rfl⟩
    · change selectedCellEuclideanInverse data hclean howner hnonescape hne n
        (WithLp.toLp 2 (p0.fst, (e w).snd)) = z
      rw [hq]
      change ψ (e.symm (e w)) = z
      rw [e.symm_apply_apply, hψ]

/-- Injectivity is automatic on the full actual selected section: every
inserted coordinate is inside the genuine partial chart target. -/
theorem selectedZeroNormalSection_inverse_injOn
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    Set.InjOn (fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
      (WithLp.toLp 2 (p0.fst, t)))
      (selectedZeroNormalSection data hclean howner hnonescape hne n) := by
  dsimp only
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  intro t₁ ht₁ t₂ ht₂ heq
  let q₁ := WithLp.toLp 2 (p0.fst, t₁)
  let q₂ := WithLp.toLp 2 (p0.fst, t₂)
  have hq₁ : q₁ ∈ chart.target := by
    change q₁ ∈ e '' selectedCellChartImage data hclean howner hnonescape hne n at ht₁
    obtain ⟨w, hw, hqw⟩ := ht₁
    rw [← hqw]
    exact selectedCell_euclideanCoordinate_mem_chart_target
      data hclean howner hnonescape hne n w hw
  have hq₂ : q₂ ∈ chart.target := by
    change q₂ ∈ e '' selectedCellChartImage data hclean howner hnonescape hne n at ht₂
    obtain ⟨w, hw, hqw⟩ := ht₂
    rw [← hqw]
    exact selectedCell_euclideanCoordinate_mem_chart_target
      data hclean howner hnonescape hne n w hw
  have hchart : chart.symm q₁ = chart.symm q₂ := by
    have hval (q : _) : selectedCellEuclideanInverse data hclean howner hnonescape hne n q =
        chart.symm q := by
      change selectedCellPhysicalInverse data hclean howner hnonescape hne n (e.symm q) = _
      rw [selectedCellPhysicalInverse_eq_euclideanChart_symm]
      have he : WithLp.toLp 2
          ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm
            (e.symm q)) = q := by
        change e (e.symm q) = q
        exact e.apply_symm_apply q
      rw [he]
    rw [← hval q₁, ← hval q₂]
    exact heq
  have hqeq : q₁ = q₂ := by
    calc
      q₁ = chart (chart.symm q₁) := (chart.right_inv hq₁).symm
      _ = chart (chart.symm q₂) := by rw [hchart]
      _ = q₂ := chart.right_inv hq₂
  have := congrArg (fun q => q.snd) hqeq
  simpa only [q₁, q₂, WithLp.toLp_snd] using this

/-- Whole-section continuity follows from the selected physical inverse's
pointwise C¹ theorem on the actual image. -/
theorem selectedZeroNormalSection_inverse_continuousOn
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ContinuousOn (fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
      (WithLp.toLp 2 (p0.fst, t)))
      (selectedZeroNormalSection data hclean howner hnonescape hne n) := by
  dsimp only
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let g := fun t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker =>
    e.symm (WithLp.toLp 2 (p0.fst, t))
  have hg : Continuous g := by
    exact e.symm.continuous.comp (by fun_prop)
  intro t ht
  change WithLp.toLp 2 (p0.fst, t) ∈
    e '' selectedCellChartImage data hclean howner hnonescape hne n at ht
  obtain ⟨w, hw, hq⟩ := ht
  have hgw : g t = w := by
    change e.symm (WithLp.toLp 2 (p0.fst, t)) = w
    rw [← hq, e.symm_apply_apply]
  have hψ : ContinuousAt (selectedCellPhysicalInverse data hclean howner hnonescape hne n)
      (g t) := by
    rw [hgw]
    exact (selectedCellPhysicalInverse_contDiffAt data hclean howner hnonescape hne n w
      hw).continuousAt
  have hcomp := hψ.comp hg.continuousAt
  change ContinuousWithinAt (fun u => selectedCellEuclideanInverse
    data hclean howner hnonescape hne n (WithLp.toLp 2 (p0.fst, u)))
    (selectedZeroNormalSection data hclean howner hnonescape hne n) t
  exact hcomp.continuousWithinAt

/-- The selected inverse is C¹ at every point of the full section, using
the certified nonzero chart determinant on the actual selected image. -/
theorem selectedZeroNormalSection_inverse_contDiffAt
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne n,
      ContDiffAt ℝ 1 (fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne n
        (WithLp.toLp 2 (p0.fst, u))) t := by
  dsimp only
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let g := fun t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker =>
    e.symm (WithLp.toLp 2 (p0.fst, t))
  have hins : ContDiff ℝ 1 (fun t :
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker =>
        WithLp.toLp 2 (p0.fst, t)) := by
    exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).comp
      (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ 1 g := e.symm.contDiff.comp hins
  intro t ht
  change WithLp.toLp 2 (p0.fst, t) ∈
    e '' selectedCellChartImage data hclean howner hnonescape hne n at ht
  obtain ⟨w, hw, hq⟩ := ht
  have hgw : g t = w := by
    change e.symm (WithLp.toLp 2 (p0.fst, t)) = w
    rw [← hq, e.symm_apply_apply]
  have hψ : ContDiffAt ℝ 1 (selectedCellPhysicalInverse data hclean howner hnonescape hne n)
      (g t) := by
    rw [hgw]
    exact selectedCellPhysicalInverse_contDiffAt data hclean howner hnonescape hne n w hw
  exact hψ.comp t hg.contDiffAt

theorem selectedCellPhysicalInverse_fderiv_injective
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    Function.Injective (fderiv ℝ
      (selectedCellPhysicalInverse data hclean howner hnonescape hne n) w) := by
  have hfloor : 0 < |(localCOVCellDerivative data hclean
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
      (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
      (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)).det| :=
    lt_of_lt_of_le
      (selectedCellDeterminantFloor_pos data hclean howner hnonescape hne n)
      (selectedCellDeterminantFloor_le_forwardJacobian
        data hclean howner hnonescape hne n w hw)
  have hJ : 0 < selectedCellInverseJacobian data hclean howner hnonescape hne n w := by
    change 0 < |(localCOVCellDerivative data hclean
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
      (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
      (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)).det|⁻¹
    exact inv_pos.mpr hfloor
  let D := fderiv ℝ (selectedCellPhysicalInverse data hclean howner hnonescape hne n) w
  have habs : 0 < |D.det| := by
    rw [← selectedCellInverseJacobian_eq_abs_det_fderiv
      data hclean howner hnonescape hne n w hw]
    exact hJ
  have hnorm : D.toLinearMap.normDet ≠ 0 := by
    rw [LinearMap.normDet_eq_abs_det]
    exact ne_of_gt habs
  exact (D.toLinearMap.normDet_ne_zero_tfae.out 0 4).mp hnorm

theorem selectedZeroNormalSection_inverse_fderiv_injective
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne n,
      Function.Injective (fderiv ℝ
        (fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne n
          (WithLp.toLp 2 (p0.fst, u))) t) := by
  dsimp only
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  let q := fun u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker =>
    WithLp.toLp 2 (p0.fst, u)
  let g := fun u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker =>
    e.symm (q u)
  let f := fun u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker =>
    selectedCellEuclideanInverse data hclean howner hnonescape hne n (q u)
  intro t ht
  change q t ∈ e '' selectedCellChartImage data hclean howner hnonescape hne n at ht
  obtain ⟨w, hw, hqw⟩ := ht
  have hgw : g t = w := by
    change e.symm (q t) = w
    rw [← hqw, e.symm_apply_apply]
  have hq : HasFDerivAt q
      (euclideanProductInr
        (fderiv ℝ data.forward x).toLinearMap.range
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) t := by
    have h := ((WithLp.prodContinuousLinearEquiv 2 ℝ
      (fderiv ℝ data.forward x).toLinearMap.range
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker).symm.hasFDerivAt).comp
        t ((hasFDerivAt_const p0.fst t).prodMk (hasFDerivAt_id t))
    convert h using 1 <;> rfl
  have hg : HasFDerivAt g
      (e.symm.toContinuousLinearMap.comp
        (euclideanProductInr
          (fderiv ℝ data.forward x).toLinearMap.range
          (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) t :=
    e.symm.hasFDerivAt.comp t hq
  have hψ : HasFDerivAt ψ (fderiv ℝ ψ w) (g t) := by
    rw [hgw]
    exact ((selectedCellPhysicalInverse_contDiffAt
      data hclean howner hnonescape hne n w hw).differentiableAt
        (by norm_num)).hasFDerivAt
  have hcomp : HasFDerivAt f
      ((fderiv ℝ ψ w).comp (e.symm.toContinuousLinearMap.comp
        (euclideanProductInr
          (fderiv ℝ data.forward x).toLinearMap.range
          (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))) t := by
    change HasFDerivAt (fun u => ψ (g u)) _ t
    exact hψ.comp t hg
  have hderiv := hcomp.fderiv
  change fderiv ℝ f t = _ at hderiv
  rw [hderiv]
  intro a b hab
  apply euclideanProductInr_injective
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  apply e.symm.injective
  apply selectedCellPhysicalInverse_fderiv_injective
    data hclean howner hnonescape hne n w hw
  exact hab

/-- The Hausdorff area of the entire literal physical selected zero cell,
derived from the actual selected inverse on its whole zero-normal section. -/
theorem selectedZeroNormalSection_physical_zero_cell_hausdorff_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let T := selectedZeroNormalSection data hclean howner hnonescape hne n
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
      (WithLp.toLp 2 (p0.fst, t))
    let k := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    μHE[k] (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      data.zeroFibre) = ∫⁻ t in T, ENNReal.ofReal (fderiv ℝ f t).toLinearMap.normDet
      ∂(Measure.euclideanHausdorffMeasure k) := by
  dsimp only
  rw [← selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
    data hclean howner hnonescape hne n]
  have hstrict : ∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne n,
      HasStrictFDerivAt
        (fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne n
          (WithLp.toLp 2
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num))
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).fst, u)))
        (fderiv ℝ (fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne n
          (WithLp.toLp 2
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num))
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).fst, u))) t) t := by
    intro t ht
    exact (selectedZeroNormalSection_inverse_contDiffAt
      data hclean howner hnonescape hne n t ht).hasStrictFDerivAt (by norm_num)
  exact hausdorff_image_eq_integral_normDet_of_strict_immersion
    (measurableSet_selectedZeroNormalSection data hclean howner hnonescape hne n)
    (selectedZeroNormalSection_inverse_continuousOn
      data hclean howner hnonescape hne n)
    (selectedZeroNormalSection_inverse_injOn
      data hclean howner hnonescape hne n)
    hstrict (selectedZeroNormalSection_inverse_fderiv_injective
      data hclean howner hnonescape hne n) (by
      intro t ht
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let p0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let f := fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne n
        (WithLp.toLp 2 (p0.fst, u))
      have hC1 : ContDiffAt ℝ 1 f t :=
        selectedZeroNormalSection_inverse_contDiffAt
          data hclean howner hnonescape hne n t ht
      have hD : ContinuousAt (fderiv ℝ f) t := hC1.continuousAt_fderiv (by norm_num)
      have hA : ContinuousAt (fun u => (fderiv ℝ f u).adjoint) t :=
        ContinuousLinearMap.adjoint.continuous.continuousAt.comp hD
      have hG : ContinuousAt (fun u => (fderiv ℝ f u).adjoint ∘L fderiv ℝ f u) t :=
        hA.clm_comp hD
      have hdet : ContinuousAt (fun u => ((fderiv ℝ f u).adjoint ∘L
          fderiv ℝ f u).det) t :=
        ContinuousLinearMap.continuous_det.continuousAt.comp hG
      have hsqrt : ContinuousAt (fun u => √(((fderiv ℝ f u).adjoint ∘L
          fderiv ℝ f u).det)) t :=
        Real.continuous_sqrt.continuousAt.comp hdet
      have hnorm (u) : (fderiv ℝ f u).toLinearMap.normDet =
          √(((fderiv ℝ f u).adjoint ∘L fderiv ℝ f u).det) := by
        let D := fderiv ℝ f u
        have hp : 0 ≤ D.toLinearMap.normDet := LinearMap.normDet_nonneg _
        calc
          D.toLinearMap.normDet = √(D.toLinearMap.normDet ^ 2) := by
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hp]
          _ = √((D.adjoint ∘L D).det) := by
            congr 1
            exact D.normDet_sq
      change ContinuousAt (fun u => (fderiv ℝ f u).toLinearMap.normDet) t
      have heq : (fun u => (fderiv ℝ f u).toLinearMap.normDet) =
          (fun u => √(((fderiv ℝ f u).adjoint ∘L fderiv ℝ f u).det)) :=
        funext hnorm
      rw [heq]
      exact hsqrt)

end
end VPSP.N2SelectedCellGlobalZeroNormalArea20260926

#print axioms VPSP.N2SelectedCellGlobalZeroNormalArea20260926.selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
#print axioms VPSP.N2SelectedCellGlobalZeroNormalArea20260926.selectedZeroNormalSection_inverse_injOn
#print axioms VPSP.N2SelectedCellGlobalZeroNormalArea20260926.selectedZeroNormalSection_inverse_continuousOn
#print axioms VPSP.N2SelectedCellGlobalZeroNormalArea20260926.selectedCellPhysicalInverse_fderiv_injective
#print axioms VPSP.N2SelectedCellGlobalZeroNormalArea20260926.selectedZeroNormalSection_inverse_fderiv_injective
#print axioms VPSP.N2SelectedCellGlobalZeroNormalArea20260926.selectedZeroNormalSection_physical_zero_cell_hausdorff_area
