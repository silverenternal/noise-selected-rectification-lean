import Research.NoiseSelectedRectification.N1N2LocalPhysicalGqCharge20260927

/-! Countable tangent-ball exhaustion of the selected zero section. This is
an exact monotone-convergence identity for physical `G_q` charge on the
original allocation; it does not extend N1's small-radius rectangle estimate
or make its local constants uniform. -/

namespace VPSP.N1N2SelectedChargeExhaustion20260927
set_option maxHeartbeats 3000000

open Set Metric MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.N1N2LocalPhysicalGqCharge20260927
open VPSP.N1N2SelectedPrincipalExactGeometry20260927
open VPSP.N1N2CommonEnergySafeLocalGq20260927
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925
open VPSP.N1EnergySafeIntegratedFiniteNoiseCharge20260925
open VPSP.N1N2EnergySafeFiniteFactor20260927
open VPSP.N1GenericActualZeroSliceGqCharge20260925
open VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSPivotNormalScale
open VPSP.P1CleanStratumBorelPivotAtlas

noncomputable section

theorem lintegral_iUnion_mono_sets
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (S : ℕ → Set X) (hS : ∀ n, MeasurableSet (S n))
    (hmono : Monotone S) (w : X → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x in ⋃ n, S n, w x ∂mu) = ⨆ n, ∫⁻ x in S n, w x ∂mu := by
  have hm : ∀ n, Measurable ((S n).indicator w) := by
    intro n
    exact hw.indicator (hS n)
  have hmono' : Monotone (fun n x => (S n).indicator w x) := by
    intro a b hab x
    change (S a).indicator w x ≤ (S b).indicator w x
    by_cases hx : x ∈ S a
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmono hab hx)]
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  calc
    (∫⁻ x in ⋃ n, S n, w x ∂mu) =
      ∫⁻ x, ((⋃ n, S n).indicator w) x ∂mu := by
        rw [lintegral_indicator]
        exact MeasurableSet.iUnion hS
    _ = ∫⁻ x, ⨆ n, (S n).indicator w x ∂mu := by
      congr 1
      funext x
      exact Set.indicator_iUnion_apply (M := ℝ≥0∞) rfl S w x
    _ = ⨆ n, ∫⁻ x, (S n).indicator w x ∂mu :=
      lintegral_iSup hm hmono'
    _ = ⨆ n, ∫⁻ x in S n, w x ∂mu := by
      congr 1
      funext n
      rw [lintegral_indicator (hS n)]

/-- The same selected allocation's full physical `G_q` charge is the
supremum of charges on its ball-truncated zero-section images. -/
theorem selectedCellGq_eq_iSup_ballTruncations
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne i,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
        ∂Measure.euclideanHausdorffMeasure k) =
      ⨆ n : ℕ, (∫⁻ z in f ''
        (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
          closedBall p0.snd (n : ℝ)),
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure k) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  let T : ℕ → Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker :=
    fun n => selectedZeroNormalSection data hclean howner hnonescape hne i ∩
      closedBall p0.snd (n : ℝ)
  let S : ℕ → Set (NSRSAmbient d) := fun n => f '' T n
  let w : NSRSAmbient d → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
  have hTm : ∀ n, MeasurableSet (T n) := by
    intro n
    exact (measurableSet_selectedZeroNormalSection data hclean howner hnonescape hne i).inter
      measurableSet_closedBall
  have hTsub : ∀ n, T n ⊆ selectedZeroNormalSection data hclean howner hnonescape hne i :=
    fun n => Set.inter_subset_left
  have hSm : ∀ n, MeasurableSet (S n) := by
    intro n
    exact (hTm n).image_of_continuousOn_injOn
      ((selectedZeroNormalSection_inverse_continuousOn
        data hclean howner hnonescape hne i).mono (hTsub n))
      ((selectedZeroNormalSection_inverse_injOn
        data hclean howner hnonescape hne i).mono (hTsub n))
  have hmono : Monotone S := by
    intro a b hab
    apply image_mono
    exact inter_subset_inter_right _
      (closedBall_subset_closedBall (by exact_mod_cast hab))
  have hTcover : (⋃ n, T n) = selectedZeroNormalSection data hclean howner hnonescape hne i := by
    simp only [T, ← Set.inter_iUnion, Metric.iUnion_closedBall_nat, Set.inter_univ]
  have hScovers : (⋃ n, S n) = nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne i := by
    rw [← Set.image_iUnion, hTcover,
      ← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum]
    exact selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
      data hclean howner hnonescape hne i
  have hw : Measurable w :=
    (measurable_closedGridDerivedIntrinsicGqIntegrand q data hclean.1).ennreal_ofReal
  have hlim := lintegral_iUnion_mono_sets
    (Measure.euclideanHausdorffMeasure k) S hSm hmono w hw
  rw [hScovers] at hlim
  simpa only [S, T, w, f, p0, x] using hlim

/-- Exact uniformity interface for an attempted full-cell N1 exhaustion.
The premise asks for one coefficient on every expanding ball; the existing
small-radius geometry theorem does not provide those estimates. -/
theorem iSup_normalRectangleMass_le_fullCellGq_of_uniform_ballBounds
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (epsilon : ℝ) (C : ℝ≥0∞)
    (hball : ∀ n : ℕ,
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
      let p0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
        (WithLp.toLp 2 (p0.fst, t))
      let T := selectedZeroNormalSection data hclean howner hnonescape hne i ∩
        closedBall p0.snd (n : ℝ)
      finiteNoiseCellMass hclean prior stratumDim
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i)
        x (n : ℝ) epsilon T ≤
        C * (∫⁻ z in f '' T,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k)) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    (⨆ n : ℕ, finiteNoiseCellMass hclean prior stratumDim
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i)
      x (n : ℝ) epsilon
      (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
        closedBall p0.snd (n : ℝ))) ≤
      C * (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
        data hclean howner hnonescape hne i,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure k) := by
  have hcharge := selectedCellGq_eq_iSup_ballTruncations
    q k data hclean howner hnonescape hne i
  rw [hcharge, ENNReal.mul_iSup]
  exact iSup_le fun n => le_iSup_of_le n (hball n)

/-- Local positive upper bounds on every compact ball do not imply one
finite bound on the exhausting union. This elementary model isolates the
missing uniform-Gram argument in the local-to-global step. -/
theorem compactBallGramCeilings_do_not_imply_globalCeiling :
    (∀ r : ℝ, 0 ≤ r → ∃ D : ℝ, 0 ≤ D ∧
      ∀ t ∈ closedBall (0 : ℝ) r, 1 + |t| ≤ D) ∧
    ¬ ∃ D : ℝ, ∀ t : ℝ, 1 + |t| ≤ D := by
  constructor
  · intro r hr
    refine ⟨r + 1, by linarith, ?_⟩
    intro t ht
    have hdist : |t| ≤ r := by
      simpa [Real.dist_eq] using (mem_closedBall.mp ht)
    linarith
  · rintro ⟨D, hD⟩
    have h := hD D
    linarith [le_abs_self D]

/-- On the owned local section, exact area transport preserves the live
reciprocal Gram weight, so no separate lower or upper Gram coefficient is
needed in the local finite-noise `G_q` comparison. -/
theorem exists_sameCell_localFiniteNoise_le_localPhysicalGq_withoutGramCoefficients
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
    ∃ r > 0, HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        finiteNoiseCellMass hclean prior stratumDim α x r epsilon
          (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
            closedBall p0.snd r) ≤
          energySafeFiniteNoiseCentreBound prior x *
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
  obtain ⟨rC, hrC, _, _, _, _, hgeomC, hlocal⟩ :=
    exists_common_localGramCeiling data hclean howner hnonescape hne i prior
  obtain ⟨rP, hrP, hP⟩ :=
    exists_owned_ball_principal_eq_selected_liveGram_density
      data hclean howner hnonescape hne i
  let r := min rC rP / 2
  have hmin : 0 < min rC rP := lt_min hrC hrP
  have hr : 0 < r := half_pos hmin
  have hrC' : r ≤ rC := (div_le_self hmin.le (by norm_num)).trans (min_le_left _ _)
  have hrP' : r < rP := (div_lt_self hmin (by norm_num)).trans_le (min_le_right _ _)
  have hgeom := energySafeGeometry_of_le hclean x hrC' hgeomC
  refine ⟨r, hr, hgeom, ?_⟩
  intro epsilon hepsilon
  let T := selectedZeroNormalSection data hclean howner hnonescape hne i ∩ closedBall p0.snd r
  let S := f '' T
  let w : NSRSAmbient d → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (data.gaussianWeight z / data.normalGram z)
  have hT : MeasurableSet T :=
    (measurableSet_selectedZeroNormalSection data hclean howner hnonescape hne i).inter
      measurableSet_closedBall
  have hSm : MeasurableSet S :=
    hT.image_of_continuousOn_injOn
      ((selectedZeroNormalSection_inverse_continuousOn
        data hclean howner hnonescape hne i).mono Set.inter_subset_left)
      ((selectedZeroNormalSection_inverse_injOn
        data hclean howner hnonescape hne i).mono Set.inter_subset_left)
  have hSsub : S ⊆ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne i := by
    rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum,
      ← selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
        data hclean howner hnonescape hne i]
    exact image_mono Set.inter_subset_left
  have hgramMeas : Measurable data.normalGram := by
    change Measurable (fun z => normalGramFactor
      (rankSelectedNormalRestriction data.forward z))
    exact measurable_normalGramFactor_rankSelectedNormalRestriction data.forward hclean.1
  have hw : Measurable w :=
    ((measurable_gaussianWeight data).div hgramMeas).ennreal_ofReal
  have harea := selectedZeroSection_subcell_weighted_area
    data hclean howner hnonescape hne i hT Set.inter_subset_left w hw
  have hN1 := finiteNoiseCellMass_le_mul_energySafePrincipalCharge
    hclean prior stratumDim α
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i).property
    I hxI hr.le hepsilon hgeom T hT Set.inter_subset_right
    (by
      intro t ht
      exact (hlocal t (closedBall_subset_closedBall hrC' ht.2)).1)
    (energySafeFiniteNoiseCentreBound prior x)
    (energySafeFiniteNoiseCentreBound_ne_top prior x)
    (by
      intro t ht
      exact energySafeIntegratedFiniteNoiseFactor_le_centreBound
        hclean prior x hgeom t ht.2)
  have hprincipal : (∫⁻ t in T,
      actualZeroSlicePrincipalChargeIntegrand data hclean x t
        ∂Measure.euclideanHausdorffMeasure k) ≤
      (∫⁻ z in S, w z ∂Measure.euclideanHausdorffMeasure k) := by
    calc
      _ ≤ ∫⁻ t in T,
          ENNReal.ofReal
            (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
            w (f t) ∂Measure.euclideanHausdorffMeasure k := by
        apply setLIntegral_mono' hT
        intro t ht
        rw [hP t (closedBall_subset_ball hrP' ht.2)]
      _ = _ := by simpa only [hdim, w, f, p0, x] using harea.symm
  have hpoint : ∀ z ∈ S, w z ≤
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z) := by
    intro z hz
    have hzstratum := (hSsub hz).2
    have hgrampos : 0 < data.normalGram z :=
      VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum data α hzstratum
    exact ENNReal.ofReal_le_ofReal
      (VPSP.G2_2LocalIntrinsicGqDensityFloor20260923.gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
        q data hclean.1 z hgrampos)
  have hphys : (∫⁻ z in S, w z ∂Measure.euclideanHausdorffMeasure k) ≤
      (∫⁻ z in S,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure k) := by
    apply setLIntegral_mono' hSm
    exact hpoint
  rw [hstratumDim] at hN1
  calc
    finiteNoiseCellMass hclean prior stratumDim α x r epsilon T ≤
        energySafeFiniteNoiseCentreBound prior x *
          (∫⁻ t in T, actualZeroSlicePrincipalChargeIntegrand data hclean x t
            ∂Measure.euclideanHausdorffMeasure k) := hN1
    _ ≤ energySafeFiniteNoiseCentreBound prior x *
        (∫⁻ z in S, w z ∂Measure.euclideanHausdorffMeasure k) := by gcongr
    _ ≤ energySafeFiniteNoiseCentreBound prior x *
        (∫⁻ z in S,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k) := by gcongr
    _ = _ := by dsimp only [S, T, f, p0, x]

/-- The local rectangle can be charged to the full original selected-cell
`G_q` integral with the same centre factor. This remains a bound on the
local rectangle, not on the entire physical finite-noise cell. -/
theorem exists_localFiniteNoise_le_fullSelectedCellGq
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
    ∃ r > 0, HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        finiteNoiseCellMass hclean prior stratumDim α x r epsilon
          (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
            closedBall p0.snd r) ≤
          energySafeFiniteNoiseCentreBound prior x *
            (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
              data hclean howner hnonescape hne i,
              ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
                ∂Measure.euclideanHausdorffMeasure k) := by
  obtain ⟨r, hr, hgeom, hlocal⟩ :=
    exists_sameCell_localFiniteNoise_le_localPhysicalGq_withoutGramCoefficients
      q k data hclean howner hnonescape hne i prior stratumDim
      hdim hstratumDim I hxI
  refine ⟨r, hr, hgeom, ?_⟩
  intro epsilon hepsilon
  calc
    finiteNoiseCellMass hclean prior stratumDim
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i)
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
      r epsilon
      (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
        closedBall (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num))
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).snd r) ≤
        energySafeFiniteNoiseCentreBound prior
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d) *
          (∫⁻ z in (fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
            (WithLp.toLp 2 ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num))
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).fst, t))) ''
              (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
                closedBall (euclideanRankSelectedProductCoordinate data.forward
                  (hclean.1.of_le (by norm_num))
                  (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
                  (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).snd r),
            ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
              ∂Measure.euclideanHausdorffMeasure k) := hlocal epsilon hepsilon
    _ ≤ energySafeFiniteNoiseCentreBound prior
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d) *
          (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
            data hclean howner hnonescape hne i,
            ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
              ∂Measure.euclideanHausdorffMeasure k) := by
        gcongr
        rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum,
          ← selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
            data hclean howner hnonescape hne i]
        exact image_mono Set.inter_subset_left

end
end VPSP.N1N2SelectedChargeExhaustion20260927

#print axioms VPSP.N1N2SelectedChargeExhaustion20260927.selectedCellGq_eq_iSup_ballTruncations
#print axioms VPSP.N1N2SelectedChargeExhaustion20260927.iSup_normalRectangleMass_le_fullCellGq_of_uniform_ballBounds
#print axioms VPSP.N1N2SelectedChargeExhaustion20260927.compactBallGramCeilings_do_not_imply_globalCeiling
#print axioms VPSP.N1N2SelectedChargeExhaustion20260927.exists_sameCell_localFiniteNoise_le_localPhysicalGq_withoutGramCoefficients
#print axioms VPSP.N1N2SelectedChargeExhaustion20260927.exists_localFiniteNoise_le_fullSelectedCellGq
