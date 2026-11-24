import Research.NoiseSelectedRectification.N1N2EnergySafeFiniteFactor20260927
import Research.NoiseSelectedRectification.N2SelectedZeroSectionWeightedGqBudget20260926

/-! Local weighted area transport and a compact selected zero-section Gram
ceiling. The physical charge below is restricted to the local zero-section
image, rather than the entire selected stratum cell. -/

namespace VPSP.N1N2LocalPhysicalGqCharge20260927
set_option maxHeartbeats 2000000

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSFixedLevelSlice
open VPSP.P2ActualTangentSliceArea
open VPSP.P2OwnedSliceNormalGramContinuity
open VPSP.N2SelectedCellLocalTangentArea20260926
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926
open VPSP.N2SelectedZeroSectionWeightedGqBudget20260926
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget
open VPSP.N1N2CommonEnergySafeLocalGq20260927
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925
open VPSP.N1GenericActualZeroSliceGqCharge20260925
open VPSP.N1EnergySafeIntegratedFiniteNoiseCharge20260925
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
open VPSP.N1N2EnergySafeFiniteFactor20260927
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P1CleanStratumBorelPivotAtlas

noncomputable section

private theorem map_density_local_area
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

theorem selectedZeroSection_subcell_weighted_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    {T : Set (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker}
    (hT : MeasurableSet T)
    (hTsub : T ⊆ selectedZeroNormalSection data hclean howner hnonescape hne i)
    (w : NSRSAmbient d → ℝ≥0∞) (hw : Measurable w) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    let k := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    (∫⁻ z in f '' T, w z ∂Measure.euclideanHausdorffMeasure k) =
      ∫⁻ t in T, ENNReal.ofReal
        (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) * w (f t)
          ∂Measure.euclideanHausdorffMeasure k := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  let k := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  let mu : Measure (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker :=
    Measure.euclideanHausdorffMeasure k
  let nu : Measure (NSRSAmbient d) := Measure.euclideanHausdorffMeasure k
  let J := fun t => ENNReal.ofReal
    (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t)
  have hfc : ContinuousOn f T :=
    (selectedZeroNormalSection_inverse_continuousOn
      data hclean howner hnonescape hne i).mono hTsub
  have hJ : AEMeasurable J (mu.restrict T) :=
    ((selectedZeroSectionAreaDensity_continuousOn
      data hclean howner hnonescape hne i).mono hTsub).aemeasurable hT |>.ennreal_ofReal
  have hf : AEMeasurable f (mu.restrict T) := hfc.aemeasurable hT
  have hmap : Measure.map f ((mu.restrict T).withDensity J) = nu.restrict (f '' T) :=
    map_density_local_area mu nu f J hT hfc 0 (by
      intro B hB hBm
      exact selectedZeroSection_subcell_area
        data hclean howner hnonescape hne i (hB.trans hTsub) hBm)
  change (∫⁻ z, w z ∂nu.restrict (f '' T)) = ∫⁻ t, J t * w (f t) ∂mu.restrict T
  rw [← hmap, lintegral_map' hw.aemeasurable
    (hf.mono' (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hJ (hw.comp_aemeasurable hf)

/-- A Gram ceiling only on the local physical image charges its Gaussian
area to the intrinsic `G_q` integral over that same local image. -/
theorem selectedZeroSection_subcellGaussianArea_le_localGq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    (hdim : Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker = k)
    {T : Set (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker}
    (hT : MeasurableSet T)
    (hTsub : T ⊆ selectedZeroNormalSection data hclean howner hnonescape hne i)
    {D : ℝ} (hD : 0 ≤ D)
    (hgram : ∀ z ∈
      (fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
        (WithLp.toLp 2 ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num))
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).fst, t))) '' T,
      data.normalGram z ≤ D) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    (∫⁻ t in T,
      ENNReal.ofReal (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
        ENNReal.ofReal (data.gaussianWeight (f t))
          ∂Measure.euclideanHausdorffMeasure k) ≤
      ENNReal.ofReal D *
        (∫⁻ z in f '' T,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  let S := f '' T
  have hSsub : S ⊆ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne i := by
    rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum,
      ← selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
        data hclean howner hnonescape hne i]
    exact image_mono hTsub
  have hSm : MeasurableSet S :=
    hT.image_of_continuousOn_injOn
      ((selectedZeroNormalSection_inverse_continuousOn
        data hclean howner hnonescape hne i).mono hTsub)
      ((selectedZeroNormalSection_inverse_injOn
        data hclean howner hnonescape hne i).mono hTsub)
  have hpoint : ∀ z ∈ S,
      ENNReal.ofReal (data.gaussianWeight z) ≤
        ENNReal.ofReal D *
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z) := by
    intro z hz
    have hstratum : z ∈ data.stratum
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i) :=
      (hSsub hz).2
    have hgrampos : 0 < data.normalGram z :=
      VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum data _ hstratum
    have hgauss : 0 ≤ data.gaussianWeight z := by
      unfold NSRSFibreSkeleton.gaussianWeight
      exact (Real.exp_pos _).le
    have hfloor := VPSP.G2_2LocalIntrinsicGqDensityFloor20260923.gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
      q data hclean.1 z hgrampos
    have hratio : data.gaussianWeight z ≤
        D * (data.gaussianWeight z / data.normalGram z) := by
      calc
        data.gaussianWeight z ≤ (D * data.gaussianWeight z) / data.normalGram z :=
          (le_div_iff₀ hgrampos).2 (by
            calc
              data.gaussianWeight z * data.normalGram z ≤
                  data.gaussianWeight z * D :=
                mul_le_mul_of_nonneg_left (hgram z hz) hgauss
              _ = D * data.gaussianWeight z := mul_comm _ _)
        _ = D * (data.gaussianWeight z / data.normalGram z) := by ring
    calc
      ENNReal.ofReal (data.gaussianWeight z) ≤
          ENNReal.ofReal (D * closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z) :=
        ENNReal.ofReal_le_ofReal
          (hratio.trans (mul_le_mul_of_nonneg_left hfloor hD))
      _ = _ := ENNReal.ofReal_mul hD
  have hweighted := selectedZeroSection_subcell_weighted_area
    data hclean howner hnonescape hne i hT hTsub
      (fun z => ENNReal.ofReal (data.gaussianWeight z))
      (measurable_gaussianWeight data).ennreal_ofReal
  have hbound : (∫⁻ z in S, ENNReal.ofReal (data.gaussianWeight z)
      ∂Measure.euclideanHausdorffMeasure k) ≤
      ENNReal.ofReal D * (∫⁻ z in S,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure k) := by
    calc
      _ ≤ ∫⁻ z in S, ENNReal.ofReal D *
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k := by
        apply setLIntegral_mono' hSm
        exact hpoint
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hweighted' : (∫⁻ t in T,
      ENNReal.ofReal (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
        ENNReal.ofReal (data.gaussianWeight (f t))
          ∂Measure.euclideanHausdorffMeasure k) =
      (∫⁻ z in S, ENNReal.ofReal (data.gaussianWeight z)
          ∂Measure.euclideanHausdorffMeasure k) := by
    simpa only [hdim] using hweighted.symm
  exact hweighted'.trans_le hbound

/-- The local physical charge is a genuine restriction of the original
selected cell's charge. This comparison does not make the local Gram ceiling
uniform over all selected cells. -/
theorem selectedZeroSection_subcellGq_le_fullCellGq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    {T : Set (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker}
    (hTsub : T ⊆ selectedZeroNormalSection data hclean howner hnonescape hne i) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    (∫⁻ z in f '' T,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
        ∂Measure.euclideanHausdorffMeasure k) ≤
      (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
        data hclean howner hnonescape hne i,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure k) := by
  have hfull := selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
    data hclean howner hnonescape hne i
  have hsub : (fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).fst, t))) '' T ⊆
      nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne i := by
    rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum, ← hfull]
    exact image_mono hTsub
  exact lintegral_mono_set hsub

/-- A finite local Gram ceiling on the compact closed tangent ball is
obtained from the owned normal-Gram continuity. -/
theorem exists_common_localGramCeiling
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    {mu : Measure (NSRSAmbient d)}
    (prior : VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility data mu) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    ∃ r > 0, ∃ c > 0, ∃ D : ℝ, 0 ≤ D ∧
      HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r ∧
      (∀ t ∈ closedBall p0.snd r,
        actualZeroSlice data hclean x t ∈ data.stratum α ∧
        c ≤ data.normalGram (f t) ∧ data.normalGram (f t) ≤ D ∧
        actualZeroSlicePrincipalChargeIntegrand data hclean x t ≤
          ENNReal.ofReal c⁻¹ *
            (ENNReal.ofReal
              (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
              ENNReal.ofReal (data.gaussianWeight (f t)))) := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  obtain ⟨rC, hrC, c, hc, hgeomC, hlocal⟩ :=
    exists_common_energySafe_owned_principal_ball
      data hclean howner hnonescape hne i prior
  obtain ⟨rO, hrO, _, _, hcont, _⟩ :=
    exists_owned_inverseSlice_normalGram_continuous_ball data hclean howner α
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i).property
  have hbase : (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2 = p0.snd := by
    have hp : WithLp.ofLp p0 = rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x :=
      congrFun (rankSelectedProductCoordinate_eq_chart data.forward
        (hclean.1.of_le (by norm_num)) x) x
    exact (congrArg Prod.snd hp).symm
  rw [hbase] at hcont
  let r := min rC rO / 2
  have hmin : 0 < min rC rO := lt_min hrC hrO
  have hr : 0 < r := half_pos hmin
  have hrC' : r ≤ rC := (div_le_self hmin.le (by norm_num)).trans (min_le_left _ _)
  have hrO' : r < rO :=
    (div_lt_self hmin (by norm_num)).trans_le (min_le_right _ _)
  have hsub : closedBall p0.snd r ⊆ ball p0.snd rO :=
    closedBall_subset_ball hrO'
  have hcont' : ContinuousOn
      (fun t => data.normalGram (f t)) (closedBall p0.snd r) := by
    have hf : f = inverseTangentSlice data hclean x := by
      funext t
      exact selectedCellEuclideanInverse_zeroNormal_eq_inverseTangentSlice
        data hclean howner hnonescape hne i t
    change ContinuousOn (data.normalGram ∘ f) (closedBall p0.snd r)
    rw [hf]
    exact hcont.mono hsub
  obtain ⟨B, hB⟩ := (isCompact_closedBall p0.snd r).bddAbove_image hcont'
  let D := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  have hupper : ∀ t ∈ closedBall p0.snd r, data.normalGram (f t) ≤ D := by
    intro t ht
    exact (hB ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  refine ⟨r, hr, c, hc, D, hD,
    energySafeGeometry_of_le hclean x hrC' hgeomC, ?_⟩
  intro t ht
  obtain ⟨howned, hfloor, hprincipal⟩ := hlocal t
    (closedBall_subset_closedBall hrC' ht)
  exact ⟨howned, hfloor, hupper t ht, hprincipal⟩

/-- The local N1 finite-noise rectangle is charged to the intrinsic `G_q`
integral over exactly its selected physical zero-section image. The Gram
ceiling is derived on the same closed ball; it is not a whole-cell ceiling. -/
theorem exists_sameCell_localFiniteNoise_le_localPhysicalGq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (hdim : Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker = k)
    (hstratumDim : stratumDim
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i) = k)
    (I : Finset (Fin m))
    (hxI : (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d) ∈
      normalPivotCell data.forward I) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    ∃ r > 0, ∃ c > 0, ∃ D : ℝ, 0 ≤ D ∧
      HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        finiteNoiseCellMass hclean prior stratumDim α x r epsilon
          (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
            closedBall p0.snd r) ≤
          energySafeFiniteNoiseCentreBound prior x * ENNReal.ofReal c⁻¹ *
            ENNReal.ofReal D *
            (∫⁻ z in f '' (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
              closedBall p0.snd r),
              ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
                ∂Measure.euclideanHausdorffMeasure k) := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  obtain ⟨r, hr, c, hc, D, hD, hgeom, hlocal⟩ :=
    exists_common_localGramCeiling data hclean howner hnonescape hne i prior
  refine ⟨r, hr, c, hc, D, hD, hgeom, ?_⟩
  intro epsilon hepsilon
  let T := selectedZeroNormalSection data hclean howner hnonescape hne i ∩ closedBall p0.snd r
  let G := fun t => ENNReal.ofReal
    (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
      ENNReal.ofReal (data.gaussianWeight (f t))
  have hT : MeasurableSet T :=
    (measurableSet_selectedZeroNormalSection data hclean howner hnonescape hne i).inter
      measurableSet_closedBall
  have hN1 := finiteNoiseCellMass_le_mul_energySafePrincipalCharge
    hclean prior stratumDim α
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i).property
    I hxI hr.le hepsilon hgeom T hT Set.inter_subset_right
    (by intro t ht; exact (hlocal t ht.2).1)
    (energySafeFiniteNoiseCentreBound prior x)
    (energySafeFiniteNoiseCentreBound_ne_top prior x)
    (by
      intro t ht
      exact energySafeIntegratedFiniteNoiseFactor_le_centreBound
        hclean prior x hgeom t ht.2)
  have hprincipalInt : (∫⁻ t in T,
      actualZeroSlicePrincipalChargeIntegrand data hclean x t
        ∂Measure.euclideanHausdorffMeasure k) ≤
      ENNReal.ofReal c⁻¹ * (∫⁻ t in T, G t
        ∂Measure.euclideanHausdorffMeasure k) := by
    calc
      _ ≤ ∫⁻ t in T, ENNReal.ofReal c⁻¹ * G t
          ∂Measure.euclideanHausdorffMeasure k := by
        apply setLIntegral_mono' hT
        intro t ht
        exact (hlocal t ht.2).2.2.2
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hlocalGq : (∫⁻ t in T, G t
      ∂Measure.euclideanHausdorffMeasure k) ≤
      ENNReal.ofReal D * (∫⁻ z in f '' T,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure k) := by
    exact selectedZeroSection_subcellGaussianArea_le_localGq
      q k data hclean howner hnonescape hne i hdim hT Set.inter_subset_left
      hD (by
        intro z hz
        obtain ⟨t, ht, rfl⟩ := hz
        exact (hlocal t ht.2).2.2.1)
  rw [hstratumDim] at hN1
  calc
    finiteNoiseCellMass hclean prior stratumDim α x r epsilon T ≤
        energySafeFiniteNoiseCentreBound prior x *
          (∫⁻ t in T, actualZeroSlicePrincipalChargeIntegrand data hclean x t
            ∂Measure.euclideanHausdorffMeasure k) := hN1
    _ ≤ energySafeFiniteNoiseCentreBound prior x *
        (ENNReal.ofReal c⁻¹ * (∫⁻ t in T, G t
          ∂Measure.euclideanHausdorffMeasure k)) := by gcongr
    _ ≤ energySafeFiniteNoiseCentreBound prior x *
        (ENNReal.ofReal c⁻¹ * (ENNReal.ofReal D *
          (∫⁻ z in f '' T,
            ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
              ∂Measure.euclideanHausdorffMeasure k))) := by gcongr
    _ = _ := by
      simp only [mul_assoc]
      dsimp only [f, T, p0, x]

end
end VPSP.N1N2LocalPhysicalGqCharge20260927

#print axioms VPSP.N1N2LocalPhysicalGqCharge20260927.selectedZeroSection_subcell_weighted_area
#print axioms VPSP.N1N2LocalPhysicalGqCharge20260927.selectedZeroSection_subcellGaussianArea_le_localGq
#print axioms VPSP.N1N2LocalPhysicalGqCharge20260927.selectedZeroSection_subcellGq_le_fullCellGq
#print axioms VPSP.N1N2LocalPhysicalGqCharge20260927.exists_common_localGramCeiling
#print axioms VPSP.N1N2LocalPhysicalGqCharge20260927.exists_sameCell_localFiniteNoise_le_localPhysicalGq
