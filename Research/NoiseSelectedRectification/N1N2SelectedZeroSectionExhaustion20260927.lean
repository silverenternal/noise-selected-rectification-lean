import Research.NoiseSelectedRectification.N1N2PromotedCompactSignedZeroSection20260927
import Research.NoiseSelectedRectification.N2SelectedZeroSectionWeightedGqBudget20260926

/-! Monotone compact-ball exhaustion of the original selected zero-normal
section. No finite-area or integrability hypothesis is needed for ENNReal
limits; a weighted physical identity requires only its compact-section
identities, not a separate global domination premise. -/

namespace VPSP.N1N2SelectedZeroSectionExhaustion20260927

open Set Metric MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926
open VPSP.N2SelectedZeroSectionWeightedGqBudget20260926
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

/-- Exhaustion of any tangent set by increasing closed balls, at both the
image-measure and nonnegative-integral levels. -/
theorem closedBall_exhaustion_image_measure_and_lintegral
    {E F : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSpace F]
    (T : Set E) (c : E) (f : E → F) (μ : Measure E) (ν : Measure F)
    (g : E → ℝ≥0∞) :
    (⋃ n : ℕ, T ∩ closedBall c n) = T ∧
    ν (f '' T) = ⨆ n : ℕ, ν (f '' (T ∩ closedBall c n)) ∧
    (∫⁻ t in T, g t ∂μ) =
      ⨆ n : ℕ, ∫⁻ t in T ∩ closedBall c n, g t ∂μ := by
  let C : ℕ → Set E := fun n => T ∩ closedBall c n
  have hmono : Monotone C := by
    intro n m hnm t ht
    exact ⟨ht.1, closedBall_subset_closedBall (by exact_mod_cast hnm) ht.2⟩
  have hcover : (⋃ n, C n) = T := iUnion_inter_closedBall_nat T c
  refine ⟨hcover, ?_, ?_⟩
  · have himage : (⋃ n, f '' C n) = f '' T := by
      rw [← image_iUnion, hcover]
    rw [← himage]
    have hm : Monotone (fun n => f '' C n) :=
      fun n m hnm => Set.image_mono (hmono hnm)
    exact hm.measure_iUnion
  · calc
      (∫⁻ t in T, g t ∂μ) = ∫⁻ t in ⋃ n, C n, g t ∂μ := by rw [hcover]
      _ = ⨆ n, ∫⁻ t in C n, g t ∂μ :=
        setLIntegral_iUnion_of_directed g hmono.directed_le

/-- Any collection of exact compact weighted area identities automatically
extends to the whole section. ENNReal permits infinite total charge, so no
extra global integrability is assumed. -/
theorem full_weighted_area_of_compact_ball_identites
    {E F : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSpace F]
    (T : Set E) (c : E) (f : E → F) (μ : Measure E) (ν : Measure F)
    (g : E → ℝ≥0∞)
    (hcompact : ∀ n : ℕ,
      ν (f '' (T ∩ closedBall c n)) =
        ∫⁻ t in T ∩ closedBall c n, g t ∂μ) :
    ν (f '' T) = ∫⁻ t in T, g t ∂μ := by
  obtain ⟨_, himage, hintegral⟩ :=
    closedBall_exhaustion_image_measure_and_lintegral T c f μ ν g
  rw [himage, hintegral]
  congr 1
  funext n
  exact hcompact n

/-- The original promoted physical zero-cell area is the increasing
supremum of the actual selected inverse images of compact normal-section
pieces, and simultaneously of their live selected-Jacobian integrals. -/
theorem promoted_physical_zero_cell_area_eq_compact_exhaustion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let k := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    let T := selectedZeroNormalSection data hclean howner hnonescape hne i
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    let J := fun t => ENNReal.ofReal
      (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t)
    μHE[k] (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i ∩
      data.zeroFibre) =
      ⨆ n : ℕ, μHE[k] (f '' (T ∩ closedBall p0.snd n)) ∧
    μHE[k] (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i ∩
      data.zeroFibre) =
      ⨆ n : ℕ, ∫⁻ t in T ∩ closedBall p0.snd n, J t
        ∂(Measure.euclideanHausdorffMeasure k) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let k := Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  let T := selectedZeroNormalSection data hclean howner hnonescape hne i
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  let J := fun t => ENNReal.ofReal
    (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t)
  have hexhaust := closedBall_exhaustion_image_measure_and_lintegral
    T p0.snd f (Measure.euclideanHausdorffMeasure k)
      (Measure.euclideanHausdorffMeasure k) J
  have himage := selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
    data hclean howner hnonescape hne i
  have harea := selectedZeroSection_area_eq_integral_density
    data hclean howner hnonescape hne i
  refine ⟨?_, ?_⟩
  · rw [← himage]
    exact hexhaust.2.1
  · rw [harea]
    exact hexhaust.2.2

/-- The actual promoted cell's full Gaussian-weighted zero-slice principal
charge is the supremum of its compact selected-section charges. The existing
same-allocation intrinsic G_q estimate bounds this exact limit. -/
theorem promoted_gaussian_zeroSection_compact_sup_le_cellGq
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
    {C : ℝ} (hC : 0 ≤ C)
    (hgeom : ∀ z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne i, data.normalGram z ≤ C) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let T := selectedZeroNormalSection data hclean howner hnonescape hne i
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    let J := fun t => ENNReal.ofReal
      (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t)
    (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne i,
      ENNReal.ofReal (data.gaussianWeight z) ∂Measure.euclideanHausdorffMeasure k) =
      ⨆ n : ℕ, ∫⁻ t in T ∩ closedBall p0.snd n,
        J t * ENNReal.ofReal (data.gaussianWeight (f t))
          ∂Measure.euclideanHausdorffMeasure k ∧
    (⨆ n : ℕ, ∫⁻ t in T ∩ closedBall p0.snd n,
        J t * ENNReal.ofReal (data.gaussianWeight (f t))
          ∂Measure.euclideanHausdorffMeasure k) ≤
      ENNReal.ofReal C *
        (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
          data hclean howner hnonescape hne i,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let T := selectedZeroNormalSection data hclean howner hnonescape hne i
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  let J := fun t => ENNReal.ofReal
    (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t)
  let g := fun t => J t * ENNReal.ofReal (data.gaussianWeight (f t))
  have hexhaust := (closedBall_exhaustion_image_measure_and_lintegral
    T p0.snd f (Measure.euclideanHausdorffMeasure k)
      (Measure.euclideanHausdorffMeasure k) g).2.2
  have hweighted := selectedZeroSection_weighted_area data hclean howner hnonescape hne i
    (fun z => ENNReal.ofReal (data.gaussianWeight z))
    (measurable_gaussianWeight data).ennreal_ofReal
  have hbound := selectedZeroCellGaussianArea_le_cellGq_of_normalGram_bound
    q data hclean howner hnonescape hne i k hdim hC hgeom
  have hcharge : selectedZeroCellGaussianArea data hclean howner hnonescape hne i =
      ∫⁻ t in T, g t ∂Measure.euclideanHausdorffMeasure k := by
    simp only [selectedZeroCellGaussianArea, hdim, g, J, T, f, x, p0]
  have hphysical : (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne i,
      ENNReal.ofReal (data.gaussianWeight z) ∂Measure.euclideanHausdorffMeasure k) =
      selectedZeroCellGaussianArea data hclean howner hnonescape hne i := by
    simpa only [selectedZeroCellGaussianArea, hdim, g, J, T, f, x, p0] using hweighted
  constructor
  · calc
      _ = selectedZeroCellGaussianArea data hclean howner hnonescape hne i := hphysical
      _ = ∫⁻ t in T, g t ∂Measure.euclideanHausdorffMeasure k := hcharge
      _ = _ := hexhaust
  · rw [← hexhaust, ← hcharge]
    exact hbound

end
end VPSP.N1N2SelectedZeroSectionExhaustion20260927

#print axioms VPSP.N1N2SelectedZeroSectionExhaustion20260927.closedBall_exhaustion_image_measure_and_lintegral
#print axioms VPSP.N1N2SelectedZeroSectionExhaustion20260927.full_weighted_area_of_compact_ball_identites
#print axioms VPSP.N1N2SelectedZeroSectionExhaustion20260927.promoted_physical_zero_cell_area_eq_compact_exhaustion

#print axioms VPSP.N1N2SelectedZeroSectionExhaustion20260927.promoted_gaussian_zeroSection_compact_sup_le_cellGq
