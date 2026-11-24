import Research.NoiseSelectedRectification.P2ActualPhysicalChargePrelude

/-!
# Compact-core physical rectangle cover

The local physical charge rectangle now exports enough chart geometry to
produce an open physical neighbourhood at its literal base point.  This file
uses that fact only to cover a compact subset of one literal stratum.  It
does not claim coverage of any ambient allocated source head.
-/

namespace VPSP.P2ActualPhysicalRectangleCoreCover

open Filter Topology MeasureTheory Set Metric
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanLocalGaussianCOV VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2ActualPhysicalChargePrelude

noncomputable section

/-- A selected local physical charge rectangle contains an open physical
neighbourhood of its literal base point.  The returned rectangle stays the
same compact Borel image used by the local COV estimate. -/
theorem exists_open_neighborhood_subset_actualPhysicalChargeRectangle
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    ∃ r > 0, ∃ U : Set (NSRSAmbient d),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Xi '' (WithLp.ofLp ⁻¹'
        (closedBall p0.fst r ×ˢ closedBall p0.snd r)) ∧
      IsCompact (Xi '' (WithLp.ofLp ⁻¹'
        (closedBall p0.fst r ×ˢ closedBall p0.snd r))) ∧
      MeasurableSet (Xi '' (WithLp.ofLp ⁻¹'
        (closedBall p0.fst r ×ˢ closedBall p0.snd r))) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  obtain ⟨r, hr, _hcharge, _hint, hcompact, hmeas, htarget, hagree, hlimit⟩ :=
    exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry
      hclean howner prior alpha hx
  let C : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :=
    WithLp.ofLp ⁻¹' (closedBall p0.fst r ×ˢ closedBall p0.snd r)
  let O : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :=
    WithLp.ofLp ⁻¹' (ball p0.fst r ×ˢ ball p0.snd r)
  let chart := euclideanRankSelectedProductChart data.forward hf x
  have hOopen : IsOpen O := by
    exact ((isOpen_ball.prod isOpen_ball).preimage
      (WithLp.homeomorphProd 2 _ _).continuous)
  have hOC : O ⊆ C := by
    intro q hq
    exact ⟨ball_subset_closedBall hq.1, ball_subset_closedBall hq.2⟩
  have hOtarget : O ⊆ chart.target := hOC.trans htarget
  have hUopen : IsOpen (chart.symm '' O) :=
    chart.isOpen_image_symm_of_subset_target hOopen hOtarget
  have hxsource : x ∈ chart.source := by
    rw [euclideanRankSelectedProductChart_source]
    exact mem_rankSelectedOrthogonalProductChart_source data.forward hf x
  have hp0 : p0 = chart x := by
    exact (euclideanRankSelectedProductChart_apply data.forward hf x x).symm
  have hp0O : p0 ∈ O := by
    change (WithLp.ofLp p0).1 ∈ ball p0.fst r ∧
      (WithLp.ofLp p0).2 ∈ ball p0.snd r
    simpa using And.intro (mem_ball_self (x := p0.fst) hr)
      (mem_ball_self (x := p0.snd) hr)
  have hxU : x ∈ chart.symm '' O := by
    refine ⟨p0, hp0O, ?_⟩
    rw [hp0]
    exact chart.left_inv hxsource
  have hUR : chart.symm '' O ⊆ Xi '' C := by
    intro y hy
    rcases hy with ⟨q, hqO, rfl⟩
    refine ⟨q, hOC hqO, ?_⟩
    exact (hagree q (hOC hqO)).1
  have hcompactR : IsCompact (Xi '' C) :=
    isCompact_euclideanLocalInverse_image_of_isCompact data hclean x C hcompact
      (fun q hq => (hagree q hq).2)
  have hmeasR : MeasurableSet (Xi '' C) :=
    measurableSet_euclideanLocalInverse_image data hclean x C hmeas htarget
      (fun q hq => (hagree q hq).1) (fun q hq => (hagree q hq).2)
  exact ⟨r, hr, chart.symm '' O, hUopen, hxU, hUR, hcompactR, hmeasR⟩

/-- Compactness extracts finitely many of the F-derived physical charge
rectangles covering a compact literal-stratum core.  The finite index set is
a subset of the core itself, and every returned set is explicitly certified
as one of the local rectangles.  No ambient source-head coverage follows or
is asserted. -/
theorem exists_finset_actualPhysicalChargeRectangles_cover_compact_stratum_core
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) (K : Set (NSRSAmbient d)) (hcompact : IsCompact K)
    (hK : K ⊆ data.stratum alpha) :
    ∃ R : K → Set (NSRSAmbient d), ∃ t : Finset K,
      (∀ y, IsCompact (R y) ∧ MeasurableSet (R y) ∧
        ∃ r > 0,
          R y =
            (euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) y.1) ''
              (WithLp.ofLp ⁻¹'
                (closedBall
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) y.1 y.1).fst r ×ˢ
                 closedBall
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) y.1 y.1).snd r))) ∧
      K ⊆ ⋃ y ∈ (t : Set K), R y := by
  choose r hr U hUopen hyU hUR hRcompact hRmeas using
    fun y : K => exists_open_neighborhood_subset_actualPhysicalChargeRectangle
      hclean howner prior alpha (hK y.property)
  let R : K → Set (NSRSAmbient d) := fun y =>
    (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) y.1) ''
      (WithLp.ofLp ⁻¹'
        (closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) y.1 y.1).fst (r y) ×ˢ
         closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) y.1 y.1).snd (r y)))
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover U hUopen (by
    intro z hz
    exact Set.mem_iUnion.2 ⟨⟨z, hz⟩, hyU ⟨z, hz⟩⟩)
  refine ⟨R, t, ?_, ?_⟩
  · intro y
    refine ⟨hRcompact y, hRmeas y, r y, hr y, rfl⟩
  · intro z hz
    rcases Set.mem_iUnion.1 (ht hz) with ⟨y, hy⟩
    rcases Set.mem_iUnion.1 hy with ⟨hyt, hzU⟩
    exact Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyt, hUR y hzU⟩⟩

/-- The finite physical rectangle family extracted from the local open
neighbourhoods contains a compact literal-stratum core in its interior.
The rectangles retain precisely the compact Borel images used by the local
charge estimate.  This remains a statement only about the compact core. -/
theorem exists_finset_actualPhysicalChargeRectangles_interior_cover_compact_stratum_core
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) (K : Set (NSRSAmbient d)) (hcompact : IsCompact K)
    (hK : K ⊆ data.stratum alpha) :
    ∃ R : K → Set (NSRSAmbient d), ∃ t : Finset K,
      (∀ y, IsCompact (R y) ∧ MeasurableSet (R y) ∧
        ∃ r > 0,
          R y =
            (euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) y.1) ''
              (WithLp.ofLp ⁻¹'
                (closedBall
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) y.1 y.1).fst r ×ˢ
                 closedBall
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) y.1 y.1).snd r))) ∧
      K ⊆ interior (⋃ y ∈ (t : Set K), R y) := by
  choose r hr U hUopen hyU hUR hRcompact hRmeas using
    fun y : K => exists_open_neighborhood_subset_actualPhysicalChargeRectangle
      hclean howner prior alpha (hK y.property)
  let R : K → Set (NSRSAmbient d) := fun y =>
    (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) y.1) ''
      (WithLp.ofLp ⁻¹'
        (closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) y.1 y.1).fst (r y) ×ˢ
         closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) y.1 y.1).snd (r y)))
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover U hUopen (by
    intro z hz
    exact Set.mem_iUnion.2 ⟨⟨z, hz⟩, hyU ⟨z, hz⟩⟩)
  refine ⟨R, t, ?_, ?_⟩
  · intro y
    refine ⟨hRcompact y, hRmeas y, r y, hr y, rfl⟩
  · intro z hz
    have hzU : z ∈ ⋃ y ∈ (t : Set K), U y := ht hz
    have hUopenUnion : IsOpen (⋃ y ∈ (t : Set K), U y) := by
      apply isOpen_iUnion
      intro y
      apply isOpen_iUnion
      intro _
      exact hUopen y
    have hURUnion : (⋃ y ∈ (t : Set K), U y) ⊆ ⋃ y ∈ (t : Set K), R y := by
      intro w hw
      rcases Set.mem_iUnion.1 hw with ⟨y, hw⟩
      rcases Set.mem_iUnion.1 hw with ⟨hyt, hwU⟩
      exact Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyt, hUR y hwU⟩⟩
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hUopenUnion.mem_nhds hzU) hURUnion)

end
end VPSP.P2ActualPhysicalRectangleCoreCover

#print axioms VPSP.P2ActualPhysicalRectangleCoreCover.exists_open_neighborhood_subset_actualPhysicalChargeRectangle
#print axioms VPSP.P2ActualPhysicalRectangleCoreCover.exists_finset_actualPhysicalChargeRectangles_cover_compact_stratum_core
#print axioms VPSP.P2ActualPhysicalRectangleCoreCover.exists_finset_actualPhysicalChargeRectangles_interior_cover_compact_stratum_core
