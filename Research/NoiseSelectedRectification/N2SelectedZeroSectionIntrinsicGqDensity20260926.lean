import Research.NoiseSelectedRectification.N2SelectedCellGlobalZeroNormalArea20260926
import Research.NoiseSelectedRectification.G2_2LocalIntrinsicGqDensityFloor20260923

/-! The whole selected zero-normal section has a derivative-defined area density.
Its comparison with the literal N1 G_q charge uses a bound on the tangent
area distortion times the live normal Gram at the same zero-fibre point.
No Euclidean localInverse germ agreement is needed. -/

namespace VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSNormalGramBase VPSP.P2NSRSClosedGridTaylor
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923

noncomputable section

/-- The intrinsic k-dimensional Jacobian of the actual selected zero slice. -/
def selectedZeroSectionAreaDensity
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker) : ℝ :=
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 (p0.fst, u))
  (fderiv ℝ f t).toLinearMap.normDet

/-- The selected derivative density is continuous relative to the entire
actual zero-normal section. This gives a measurable density for the area
integral without identifying the selected inverse with a strict IFT germ. -/
theorem selectedZeroSectionAreaDensity_continuousOn
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    ContinuousOn (selectedZeroSectionAreaDensity data hclean howner hnonescape hne n)
      (selectedZeroNormalSection data hclean howner hnonescape hne n) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 (p0.fst, u))
  intro t ht
  have hC1 : ContDiffAt ℝ 1 f t :=
    selectedZeroNormalSection_inverse_contDiffAt data hclean howner hnonescape hne n t ht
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
  change ContinuousWithinAt (fun u => (fderiv ℝ f u).toLinearMap.normDet)
    (selectedZeroNormalSection data hclean howner hnonescape hne n) t
  have heq : (fun u => (fderiv ℝ f u).toLinearMap.normDet) =
      (fun u => √(((fderiv ℝ f u).adjoint ∘L fderiv ℝ f u).det)) :=
    funext hnorm
  rw [heq]
  exact hsqrt.continuousWithinAt

/-- The density used by the whole-section area integral is measurable for
the restricted tangent Hausdorff measure. -/
theorem selectedZeroSectionAreaDensity_aemeasurable
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let k := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    AEMeasurable
      (fun t => ENNReal.ofReal
        (selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t))
      ((Measure.euclideanHausdorffMeasure k).restrict
        (selectedZeroNormalSection data hclean howner hnonescape hne n)) := by
  exact ((selectedZeroSectionAreaDensity_continuousOn
    data hclean howner hnonescape hne n).aemeasurable
      (measurableSet_selectedZeroNormalSection data hclean howner hnonescape hne n)).ennreal_ofReal

/-- Exact area identity on the entire literal selected zero-fibre cell, with
its density named independently of the strict IFT local inverse. -/
theorem selectedZeroSection_area_eq_integral_density
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let k := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    μHE[k] (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      data.zeroFibre) =
      ∫⁻ t in selectedZeroNormalSection data hclean howner hnonescape hne n,
        ENNReal.ofReal (selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t)
        ∂(Measure.euclideanHausdorffMeasure k) := by
  simpa only [selectedZeroSectionAreaDensity] using
    selectedZeroNormalSection_physical_zero_cell_hausdorff_area
      data hclean howner hnonescape hne n

/-- A geometric normal-times-tangent bound at a zero-fibre point transfers
the selected area density to the literal N1 closed-grid G_q charge at that
same point. The premise involves neither a Gaussian ratio nor a strict
Euclidean inverse germ. -/
theorem selectedZeroSection_areaDensity_gaussian_le_closedGridGq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker)
    (alpha : ι)
    (hz :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let p0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      selectedCellEuclideanInverse data hclean howner hnonescape hne n
        (WithLp.toLp 2 (p0.fst, t)) ∈ data.stratum alpha)
    {C : ℝ} (hC : 0 ≤ C)
    (hgeom :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let p0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let z := selectedCellEuclideanInverse data hclean howner hnonescape hne n
        (WithLp.toLp 2 (p0.fst, t))
      selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t *
        data.normalGram z ≤ C) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let z := selectedCellEuclideanInverse data hclean howner hnonescape hne n
      (WithLp.toLp 2 (p0.fst, t))
    selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t *
      data.gaussianWeight z ≤
      C * closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let z := selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 (p0.fst, t))
  let J := selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t
  have hgram : 0 < data.normalGram z := normalGram_pos_on_stratum data alpha hz
  have hfloor := gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
    q data hclean.1 z hgram
  have hgauss : 0 ≤ data.gaussianWeight z := by
    unfold NSRSFibreSkeleton.gaussianWeight
    exact (Real.exp_pos _).le
  have hratio : J ≤ C / data.normalGram z :=
    (le_div_iff₀ hgram).2 hgeom
  calc
    J * data.gaussianWeight z ≤ (C / data.normalGram z) * data.gaussianWeight z :=
      mul_le_mul_of_nonneg_right hratio hgauss
    _ = C * (data.gaussianWeight z / data.normalGram z) := by ring
    _ ≤ C * closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z :=
      mul_le_mul_of_nonneg_left hfloor hC

end
end VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926

#print axioms VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926.selectedZeroSection_area_eq_integral_density
#print axioms VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926.selectedZeroSectionAreaDensity_aemeasurable
#print axioms VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926.selectedZeroSection_areaDensity_gaussian_le_closedGridGq
