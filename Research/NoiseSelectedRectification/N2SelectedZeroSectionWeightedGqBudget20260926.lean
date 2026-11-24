import Research.NoiseSelectedRectification.N2SelectedZeroSectionIntrinsicGqDensity20260926
import Research.NoiseSelectedRectification.N2SelectedZeroCellCountableAreaBudget20260926
import Research.NoiseSelectedRectification.N2DisjointOwnerFiberGqMeasureBridge20260926
import Research.NoiseSelectedRectification.P2FixedChartAreaFormula

/-! Weighted area transport and countable G_q charging for the actual
selected zero sections of the existing disjoint allocation. -/

namespace VPSP.N2SelectedZeroSectionWeightedGqBudget20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926
open VPSP.N2SelectedZeroCellCountableAreaBudget20260926
open VPSP.N2DisjointOwnerFiberGqMeasureBridge20260926
open VPSP.P2FixedChartAreaFormula

noncomputable section

private theorem map_density_of_selected_subcell_area
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (mu : Measure X) (nu : Measure Y) (f : X → Y) (J : X → ℝ≥0∞)
    {T : Set X} (hT : MeasurableSet T) (hfc : ContinuousOn f T) (y0 : Y)
    (harea : ∀ B ⊆ T, MeasurableSet B → nu (f '' B) = ∫⁻ t in B, J t ∂mu) :
    Measure.map f ((mu.restrict T).withDensity J) = nu.restrict (f '' T) := by
  classical
  let g := T.piecewise f (fun _ => y0)
  have hg : Measurable g := hfc.measurable_piecewise continuousOn_const hT
  have heq : f =ᵐ[(mu.restrict T).withDensity J] g := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem hT] with t ht
    exact (piecewise_eq_of_mem T f (fun _ => y0) ht).symm
  rw [Measure.map_congr heq]
  ext S hS
  rw [Measure.map_apply hg hS, withDensity_apply _ (hS.preimage hg),
    Measure.restrict_restrict (hS.preimage hg),
    ← harea (g ⁻¹' S ∩ T) inter_subset_right ((hS.preimage hg).inter hT),
    Measure.restrict_apply hS]
  congr 1
  ext y
  constructor
  · rintro ⟨t, ⟨htS, htT⟩, rfl⟩
    exact ⟨by simpa [g, htT] using htS, ⟨t, htT, rfl⟩⟩
  · rintro ⟨hyS, t, htT, rfl⟩
    exact ⟨t, ⟨by simpa [g, htT] using hyS, htT⟩, rfl⟩

/-- Every measurable subcell of the full selected zero section satisfies the
same derivative area identity, enabling a weighted pushforward identity. -/
theorem selectedZeroSection_subcell_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {B : Set (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker}
    (hB : B ⊆ selectedZeroNormalSection data hclean howner hnonescape hne n)
    (hBm : MeasurableSet B) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
      (WithLp.toLp 2 (p0.fst, t))
    let k := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    μHE[k] (f '' B) = ∫⁻ t in B,
      ENNReal.ofReal (selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t)
        ∂(Measure.euclideanHausdorffMeasure k) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 (p0.fst, t))
  have hstrict : ∀ t ∈ B, HasStrictFDerivAt f (fderiv ℝ f t) t := by
    intro t ht
    exact (selectedZeroNormalSection_inverse_contDiffAt
      data hclean howner hnonescape hne n t (hB ht)).hasStrictFDerivAt (by norm_num)
  apply hausdorff_image_eq_integral_normDet_of_strict_immersion hBm
    ((selectedZeroNormalSection_inverse_continuousOn
      data hclean howner hnonescape hne n).mono hB)
    ((selectedZeroNormalSection_inverse_injOn
      data hclean howner hnonescape hne n).mono hB) hstrict
    (fun t ht => selectedZeroNormalSection_inverse_fderiv_injective
      data hclean howner hnonescape hne n t (hB ht))
    (fun t ht => by
      have hC1 : ContDiffAt ℝ 1 f t :=
        selectedZeroNormalSection_inverse_contDiffAt
          data hclean howner hnonescape hne n t (hB ht)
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
      rw [show (fun u => (fderiv ℝ f u).toLinearMap.normDet) =
        (fun u => √(((fderiv ℝ f u).adjoint ∘L fderiv ℝ f u).det)) from funext hnorm]
      exact hsqrt)

/-- Weighted area formula on the complete selected zero section and its
literal allocated physical zero cell. -/
theorem selectedZeroSection_weighted_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d → ℝ≥0∞) (hw : Measurable w) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let T := selectedZeroNormalSection data hclean howner hnonescape hne n
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
      (WithLp.toLp 2 (p0.fst, t))
    let k := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n,
      w z ∂Measure.euclideanHausdorffMeasure k) =
      ∫⁻ t in T, ENNReal.ofReal
        (selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t) * w (f t)
          ∂Measure.euclideanHausdorffMeasure k := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let T := selectedZeroNormalSection data hclean howner hnonescape hne n
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 (p0.fst, t))
  let k := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  let mu : Measure (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker :=
    Measure.euclideanHausdorffMeasure k
  let nu : Measure (NSRSAmbient d) := Measure.euclideanHausdorffMeasure k
  let J : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker → ℝ≥0∞ :=
    fun t => ENNReal.ofReal
    (selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t)
  have hT : MeasurableSet T :=
    measurableSet_selectedZeroNormalSection data hclean howner hnonescape hne n
  have hfc : ContinuousOn f T :=
    selectedZeroNormalSection_inverse_continuousOn data hclean howner hnonescape hne n
  have hJ : AEMeasurable J (mu.restrict T) :=
    selectedZeroSectionAreaDensity_aemeasurable data hclean howner hnonescape hne n
  have hf : AEMeasurable f (mu.restrict T) := hfc.aemeasurable hT
  have hmap : Measure.map f ((mu.restrict T).withDensity J) = nu.restrict (f '' T) :=
    map_density_of_selected_subcell_area mu nu f J hT hfc 0 (by
      intro B hB hBm
      exact selectedZeroSection_subcell_area
        data hclean howner hnonescape hne n hB hBm)
  have himage : f '' T = nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n := by
    rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum]
    exact selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
      data hclean howner hnonescape hne n
  change (∫⁻ z, w z ∂nu.restrict (nearLevelCanonicalAllocatedStratumSlice
    data hclean howner hnonescape hne n)) =
    ∫⁻ t, J t * w (f t) ∂mu.restrict T
  rw [← himage, ← hmap, lintegral_map' hw.aemeasurable
    (hf.mono' (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hJ (hw.comp_aemeasurable hf)

/-- The Gaussian-weighted derivative area of one actual selected zero cell. -/
def selectedZeroCellGaussianArea
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : ENNReal :=
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let T := selectedZeroNormalSection data hclean howner hnonescape hne n
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 (p0.fst, t))
  let k := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  ∫⁻ t in T, ENNReal.ofReal
    (selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t) *
      ENNReal.ofReal (data.gaussianWeight (f t))
        ∂Measure.euclideanHausdorffMeasure k

/-- A uniform upper bound on the live normal Gram is sufficient to charge
the Gaussian-weighted *selected derivative area* to the same allocated
physical slice's intrinsic G_q mass. -/
theorem selectedZeroCellGaussianArea_le_cellGq_of_normalGram_bound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n k : ℕ)
    (hdim : Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker = k)
    {C : ℝ} (hC : 0 ≤ C)
    (hgeom : ∀ z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n, data.normalGram z ≤ C) :
    selectedZeroCellGaussianArea data hclean howner hnonescape hne n ≤
      ENNReal.ofReal C *
        (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
          data hclean howner hnonescape hne n,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k) := by
  let cell := nearLevelCanonicalAllocatedStratumSlice
    data hclean howner hnonescape hne n
  have hmeas : MeasurableSet cell :=
    measurableSet_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n
  have hpoint : ∀ z ∈ cell,
      ENNReal.ofReal (data.gaussianWeight z) ≤
        ENNReal.ofReal C *
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z) := by
    intro z hz
    have hstratum : z ∈ data.stratum
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n) := hz.2
    have hgram : 0 < data.normalGram z :=
      VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum data _ hstratum
    have hgauss : 0 ≤ data.gaussianWeight z := by
      unfold NSRSFibreSkeleton.gaussianWeight
      exact (Real.exp_pos _).le
    have hfloor := VPSP.G2_2LocalIntrinsicGqDensityFloor20260923.gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
      q data hclean.1 z hgram
    have hratio : data.gaussianWeight z ≤
        C * (data.gaussianWeight z / data.normalGram z) := by
      calc
        data.gaussianWeight z ≤ (C * data.gaussianWeight z) / data.normalGram z :=
          (le_div_iff₀ hgram).2 (by
            calc
              data.gaussianWeight z * data.normalGram z ≤
                  data.gaussianWeight z * C :=
                mul_le_mul_of_nonneg_left (hgeom z hz) hgauss
              _ = C * data.gaussianWeight z := mul_comm _ _)
        _ = C * (data.gaussianWeight z / data.normalGram z) := by ring
    have hreal : data.gaussianWeight z ≤
        C * closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z :=
      hratio.trans (mul_le_mul_of_nonneg_left hfloor hC)
    calc
      ENNReal.ofReal (data.gaussianWeight z) ≤
          ENNReal.ofReal (C * closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal C *
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z) :=
        ENNReal.ofReal_mul hC
  have hweighted := selectedZeroSection_weighted_area
    data hclean howner hnonescape hne n
      (fun z => ENNReal.ofReal (data.gaussianWeight z))
      (measurable_gaussianWeight data).ennreal_ofReal
  have hcellbound : (∫⁻ z in cell, ENNReal.ofReal (data.gaussianWeight z)
      ∂Measure.euclideanHausdorffMeasure k) ≤
      ENNReal.ofReal C * (∫⁻ z in cell,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure k) := by
    calc
      _ ≤ ∫⁻ z in cell, ENNReal.ofReal C *
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k := by
        apply setLIntegral_mono' hmeas
        exact hpoint
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hweighted' : selectedZeroCellGaussianArea data hclean howner hnonescape hne n =
      ∫⁻ z in cell, ENNReal.ofReal (data.gaussianWeight z)
        ∂Measure.euclideanHausdorffMeasure k := by
    simpa only [selectedZeroCellGaussianArea, hdim] using hweighted.symm
  exact hweighted'.trans_le hcellbound

/-- The same allocation's countable Gaussian-weighted selected derivative
areas are charged to the one intrinsic owner G_q budget. -/
theorem tsum_selectedZeroCellGaussianArea_le_ownerGq_of_normalGram_bound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (hcellDim : ∀ n, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker = k)
    {C : ℝ} (hC : 0 ≤ C)
    (hgeom : ∀ n z, z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n → data.normalGram z ≤ C) :
    (∑' n, selectedZeroCellGaussianArea data hclean howner hnonescape hne n) ≤
      ENNReal.ofReal C *
        (∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha) := by
  have hcells := tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_tsum
    data hclean howner hnonescape hne q k hclean.1 stratumDim hdim
  calc
    (∑' n, selectedZeroCellGaussianArea data hclean howner hnonescape hne n) ≤
        ∑' n, ENNReal.ofReal C *
          (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
            data hclean howner hnonescape hne n,
            ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
              ∂Measure.euclideanHausdorffMeasure k) := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact selectedZeroCellGaussianArea_le_cellGq_of_normalGram_bound
        q data hclean howner hnonescape hne n k (hcellDim n) hC (hgeom n)
    _ = ENNReal.ofReal C *
        (∑' n, ∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
          data hclean howner hnonescape hne n,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k) := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right hcells _

/-- The existing unweighted selected-cell area budget and the new weighted
Gaussian/G_q budget hold simultaneously for the identical allocation and
common tangent dimension. -/
theorem selectedZeroCells_joint_area_and_gq_budgets
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (hcellDim : ∀ n, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker = k)
    {C : ℝ} (hC : 0 ≤ C)
    (hgeom : ∀ n z, z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n → data.normalGram z ≤ C) :
    (∑' n, selectedZeroCellTangentArea data hclean howner hnonescape hne n) ≤
        Measure.euclideanHausdorffMeasure k data.zeroFibre ∧
      (∑' n, selectedZeroCellGaussianArea data hclean howner hnonescape hne n) ≤
        ENNReal.ofReal C *
          (∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha) := by
  constructor
  · simpa using tsum_selectedZeroCellTangentArea_le_zeroFibre
      data hclean howner hnonescape hne k (Set.univ : Set ℕ)
        (fun n => hcellDim n)
  · exact tsum_selectedZeroCellGaussianArea_le_ownerGq_of_normalGram_bound
      q k data hclean howner hnonescape hne stratumDim hdim hcellDim hC hgeom

/-- Under a finite intrinsic owner budget and one global normal-Gram bound,
the genuine Gaussian-weighted selected derivative areas have a finite tail. -/
theorem exists_finset_selectedZeroCellGaussianArea_tail_lt_of_gq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (hcellDim : ∀ n, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker = k)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    {C : ℝ} (hC : 0 ≤ C)
    (hgeom : ∀ n z, z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n → data.normalGram z ≤ C)
    {δ : ENNReal} (hδ : 0 < δ) :
    ∃ head : Finset ℕ,
      (∑' n : {n : ℕ // n ∉ head},
        selectedZeroCellGaussianArea data hclean howner hnonescape hne n) < δ := by
  have hsum : (∑' n,
      selectedZeroCellGaussianArea data hclean howner hnonescape hne n) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbudget)
      (tsum_selectedZeroCellGaussianArea_le_ownerGq_of_normalGram_bound
        q k data hclean howner hnonescape hne stratumDim hdim hcellDim hC hgeom)
  have htendsto := ENNReal.tendsto_tsum_compl_atTop_zero hsum
  obtain ⟨head, hhead⟩ := (tendsto_order.1 htendsto).2 δ hδ |>.exists
  exact ⟨head, hhead⟩

end
end VPSP.N2SelectedZeroSectionWeightedGqBudget20260926

#print axioms VPSP.N2SelectedZeroSectionWeightedGqBudget20260926.selectedZeroSection_subcell_area
#print axioms VPSP.N2SelectedZeroSectionWeightedGqBudget20260926.selectedZeroSection_weighted_area
#print axioms VPSP.N2SelectedZeroSectionWeightedGqBudget20260926.tsum_selectedZeroCellGaussianArea_le_ownerGq_of_normalGram_bound
#print axioms VPSP.N2SelectedZeroSectionWeightedGqBudget20260926.selectedZeroCells_joint_area_and_gq_budgets
#print axioms VPSP.N2SelectedZeroSectionWeightedGqBudget20260926.exists_finset_selectedZeroCellGaussianArea_tail_lt_of_gq
