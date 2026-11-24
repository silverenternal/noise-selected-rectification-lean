import Research.NoiseSelectedRectification.P2NSRSFixedSourceWindowBorelPullback

/-!
# Fixed-source Borel image-subset pullback

A Borel ambient set that is already known to lie in the image of one derived
fixed-source window has an exact tangent pullback.  The theorem deliberately
accepts that image-subset certificate as a premise: it does not derive it from
allocation or identify a whole zero fibre.
-/

namespace VPSP.P2NSRSFixedSourceWindowImageSubset

open Set Topology MeasureTheory

/-- On a Borel coordinate window, local agreement with a continuous chart
inverse transfers every Borel subset of the witnessed actual-slice image to a
Borel tangent pullback, and re-images it exactly. -/
theorem borel_subset_actualImage_pullback
    {T Q X : Type*}
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (C : Set Q) [DecidablePred (fun q => q ∈ C)]
    (hC : MeasurableSet C)
    (coordinate : T → Q) (hcoordinate : Continuous coordinate)
    (localInverse fallback : Q → X)
    (hlocal : ContinuousOn localInverse C)
    (hfallback : ContinuousOn fallback Cᶜ)
    (actual : T → X)
    (hactual : ∀ t, coordinate t ∈ C → actual t = localInverse (coordinate t))
    (B : Set X) (hB : MeasurableSet B)
    (hBsub : B ⊆ actual '' (coordinate ⁻¹' C)) :
    MeasurableSet (coordinate ⁻¹' C ∩ actual ⁻¹' B) ∧
      actual '' (coordinate ⁻¹' C ∩ actual ⁻¹' B) = B := by
  let chartExtension := C.piecewise localInverse fallback
  have hchart : Measurable chartExtension :=
    hlocal.measurable_piecewise hfallback hC
  have hpullback_eq : coordinate ⁻¹' C ∩ actual ⁻¹' B =
      coordinate ⁻¹' (C ∩ chartExtension ⁻¹' B) := by
    ext t
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨htC, htB⟩
      refine ⟨htC, ?_⟩
      rw [show chartExtension (coordinate t) = actual t from
        (VPSP.P2NSRSFixedSourceWindowBorelPullback.fixedSourceWindow_piecewise_localInverse_eq_actual
          C localInverse fallback (coordinate t) htC (actual t) (hactual t htC))]
      exact htB
    · rintro ⟨htC, htB⟩
      refine ⟨htC, ?_⟩
      rw [← show chartExtension (coordinate t) = actual t from
        (VPSP.P2NSRSFixedSourceWindowBorelPullback.fixedSourceWindow_piecewise_localInverse_eq_actual
          C localInverse fallback (coordinate t) htC (actual t) (hactual t htC))]
      exact htB
  constructor
  · rw [hpullback_eq]
    exact (hC.inter (hB.preimage hchart)).preimage hcoordinate.measurable
  · apply Subset.antisymm
    · rintro y ⟨t, ⟨htC, htB⟩, rfl⟩
      exact htB
    · intro y hy
      obtain ⟨t, htC, hactual_eq⟩ := hBsub hy
      refine ⟨t, ⟨htC, ?_⟩, hactual_eq⟩
      simpa [hactual_eq] using hy


end VPSP.P2NSRSFixedSourceWindowImageSubset

namespace VPSP.P2NSRSFixedSourceWindowImageSubset

open Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFixedSourceCommonWindow
open VPSP.P2ActualTangentSliceArea

noncomputable section

/-- For one derived fixed-source common window, every Borel ambient set already
certified as a subset of that window's actual-slice image has a Borel tangent
pullback and is exactly recovered by re-imaging it.  The image-subset premise
is explicit, so this theorem has no allocation-to-image or whole-fibre step. -/
theorem exists_owned_common_window_borel_subset_actualImage_pullback
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    ∃ r : ℝ, 0 < r ∧
      let C := closedBall p0 r
      IsCompact C ∧ MeasurableSet C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target ∧
      (∀ t,
        WithLp.toLp 2 (p0.fst, t) ∈ C →
        actualZeroSlice data hclean x t =
          (euclideanRankSelectedProductChart data.forward hf x).symm
            (WithLp.toLp 2 (p0.fst, t))) ∧
      ∀ B : Set (NSRSAmbient d), MeasurableSet B →
        B ⊆ actualZeroSlice data hclean x ''
          ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' C) →
        MeasurableSet
          ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' C ∩
            (actualZeroSlice data hclean x) ⁻¹' B) ∧
        actualZeroSlice data hclean x ''
          ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' C ∩
            (actualZeroSlice data hclean x) ⁻¹' B) = B := by
  dsimp only
  classical
  obtain ⟨r, hr, hcompact, hC, htarget, hlocal⟩ :=
    exists_owned_common_euclidean_topological_zeroSlice_window
      data hclean howner alpha hx
  refine ⟨r, hr, hcompact, hC, htarget, ?_, ?_⟩
  · intro t ht
    exact (hlocal t ht).1
  · intro B hB hBsub
    exact borel_subset_actualImage_pullback
      (C := closedBall _ r)
      (hC := hC)
      (coordinate := fun t => WithLp.toLp 2
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t))
      (hcoordinate := (WithLp.homeomorphProd 2
        (fderiv ℝ data.forward x).toLinearMap.range
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker).symm.continuous.comp
          (continuous_const.prodMk continuous_id))
      (localInverse := (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm)
      (fallback := fun _ => x)
      (hlocal := (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).continuousOn_symm.mono htarget)
      (hfallback := continuous_const.continuousOn)
      (actual := actualZeroSlice data hclean x)
      (hactual := fun t ht => (hlocal t ht).1)
      (B := B) (hB := hB) (hBsub := hBsub)

end
end VPSP.P2NSRSFixedSourceWindowImageSubset

#print axioms VPSP.P2NSRSFixedSourceWindowImageSubset.borel_subset_actualImage_pullback
#print axioms VPSP.P2NSRSFixedSourceWindowImageSubset.exists_owned_common_window_borel_subset_actualImage_pullback
