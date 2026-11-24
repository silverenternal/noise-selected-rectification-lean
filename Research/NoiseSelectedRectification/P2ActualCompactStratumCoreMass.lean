import Research.NoiseSelectedRectification.P2FinitePhysicalRectangleAggregation

/-!
# Finite local-charge bound on a constant-rank compact stratum core

A compact literal core on which the normal rank is fixed can be covered by
finitely many actual physical charge rectangles.  The local charge theorem
then gives one simultaneous normalized mass bound for the core.  Charges may
repeat when the rectangles overlap, so this is a local compact-core result and
does not charge an allocated ambient head.
-/

namespace VPSP.P2ActualCompactStratumCoreMass

open Filter Topology MeasureTheory Set Metric
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualBochnerSliceArea
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2ActualPhysicalChargePrelude
open VPSP.P2FinitePhysicalRectangleAggregation

noncomputable section

/-- On a compact subset of one literal stratum with constant normal rank,
finitely many F-derived physical rectangles give a simultaneous eventual
bound for the normalized likelihood mass of the core.  The right-hand side is
the finite sum of the local literal zero-slice charges, with overlap retained.
No allocation or same-cell coarea assertion is used. -/
theorem exists_finset_actualPhysicalChargeRectangles_eventually_core_mass_le_sum
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) (K : Set (NSRSAmbient d)) (hcompact : IsCompact K)
    (hK : K ⊆ data.stratum alpha) (q : ℕ)
    (hrank : ∀ x ∈ K, data.normalRank x = q)
    (hintegrable : ∀ epsilon : ℝ,
      Integrable (residualGaussianLikelihood data epsilon) mu) :
    ∃ R : K → Set (NSRSAmbient d), ∃ t : Finset K, ∃ charge : K → ℝ,
      (∀ y, MeasurableSet (R y)) ∧
      (∀ y, 0 < charge y) ∧
      K ⊆ ⋃ y ∈ (t : Set K), R y ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (∫ z in K, residualGaussianLikelihood data epsilon z ∂mu) /
            epsilon ^ q ≤ ∑ y ∈ t,
              (2 * Real.pi) ^ ((q : ℝ) / 2) * (2 * charge y)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  choose r hr hcharge hcharge_int hcompactR hR htarget hagree hlocal using
    fun y : K => exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry
      hclean howner prior alpha (hK y.property)
  let R : K → Set (NSRSAmbient d) := fun y =>
    (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf y.1) ''
      (WithLp.ofLp ⁻¹'
        (closedBall
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).fst (r y) ×ˢ
         closedBall
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).snd (r y)))
  let U : K → Set (NSRSAmbient d) := fun y =>
    (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf y.1) ''
      (WithLp.ofLp ⁻¹'
        (ball
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).fst (r y) ×ˢ
         ball
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).snd (r y)))
  have hRmeas : ∀ y, MeasurableSet (R y) := by
    intro y
    exact measurableSet_euclideanLocalInverse_image data hclean y.1 _ (hR y)
      (htarget y) (fun p hp => (hagree y p hp).1)
      (fun p hp => (hagree y p hp).2)
  have hUopen : ∀ y, IsOpen (U y) := by
    intro y
    let chart := euclideanRankSelectedProductChart data.forward hf y.1
    have htarget : WithLp.ofLp ⁻¹'
        (closedBall
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).fst (r y) ×ˢ
         closedBall
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).snd (r y)) ⊆
        chart.target := by
      exact htarget y
    have hball : WithLp.ofLp ⁻¹'
        (ball
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).fst (r y) ×ˢ
         ball
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).snd (r y)) ⊆
        chart.target := by
      intro p hp
      apply htarget
      exact ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩
    have hopen : IsOpen (WithLp.ofLp ⁻¹'
        (ball
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).fst (r y) ×ˢ
         ball
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).snd (r y))) :=
      ((isOpen_ball.prod isOpen_ball).preimage
        (WithLp.homeomorphProd 2 _ _).continuous)
    have hchart : IsOpen (chart.symm '' (WithLp.ofLp ⁻¹'
        (ball
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).fst (r y) ×ˢ
         ball
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).snd (r y)))) :=
      chart.isOpen_image_symm_of_subset_target hopen hball
    have heq : U y = chart.symm '' (WithLp.ofLp ⁻¹'
        (ball
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).fst (r y) ×ˢ
         ball
          (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).snd (r y))) := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨p, hp, ?_⟩
        exact (hagree y p
          ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩).1.symm
      · rintro ⟨p, hp, rfl⟩
        refine ⟨p, hp, ?_⟩
        exact (hagree y p
          ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩).1
    rw [heq]
    exact hchart
  have hmemU : ∀ y : K, y.1 ∈ U y := by
    intro y
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1
    have hp : WithLp.ofLp p0 ∈ ball p0.fst (r y) ×ˢ ball p0.snd (r y) := by
      exact ⟨mem_ball_self (hr y), mem_ball_self (hr y)⟩
    refine ⟨p0, hp, ?_⟩
    have hsource : y.1 ∈ (euclideanRankSelectedProductChart data.forward hf y.1).source := by
      rw [euclideanRankSelectedProductChart_source]
      exact mem_rankSelectedOrthogonalProductChart_source data.forward hf y.1
    have hp0 : p0 = euclideanRankSelectedProductChart data.forward hf y.1 y.1 := by
      exact (euclideanRankSelectedProductChart_apply data.forward hf y.1 y.1).symm
    rw [(hagree y p0 ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩).1, hp0]
    exact (euclideanRankSelectedProductChart data.forward hf y.1).left_inv hsource
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover U hUopen (by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hmemU ⟨x, hx⟩⟩)
  refine ⟨R, t, fun y => ∫ z in actualZeroSlice data hclean y.1 ''
    closedBall (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).snd (r y),
    actualLiveSliceWeight data prior (fun _ => 1) z ∂
      (Measure.euclideanHausdorffMeasure (Module.finrank ℝ
        (fderiv ℝ (derivativeRangeResidual data.forward y.1) y.1).toLinearMap.ker)),
    hRmeas, ?_, ?_, ?_⟩
  · intro y
    exact hcharge y
  · intro x hx
    rcases Set.mem_iUnion.1 (ht hx) with ⟨y, hy⟩
    rcases Set.mem_iUnion.1 hy with ⟨hyt, hxU⟩
    rcases hxU with ⟨p, hp, hxp⟩
    refine Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyt, ⟨p,
      ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩, hxp⟩⟩⟩
  · have hcover : K ⊆ ⋃ y ∈ (t : Set K), R y := by
      intro x hx
      rcases Set.mem_iUnion.1 (ht hx) with ⟨y, hy⟩
      rcases Set.mem_iUnion.1 hy with ⟨hyt, hxU⟩
      rcases hxU with ⟨p, hp, hxp⟩
      exact Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyt, ⟨p,
        ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩, hxp⟩⟩⟩
    have hlocalq : ∀ y ∈ t, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        ∫ z in R y, residualGaussianLikelihood data epsilon z / epsilon ^ q ∂mu ≤
          (2 * Real.pi) ^ ((q : ℝ) / 2) *
            (2 * ∫ z in actualZeroSlice data hclean y.1 ''
              closedBall
                (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).snd (r y),
              actualLiveSliceWeight data prior (fun _ => 1) z ∂
                (Measure.euclideanHausdorffMeasure (Module.finrank ℝ
                  (fderiv ℝ (derivativeRangeResidual data.forward y.1) y.1).toLinearMap.ker))) := by
      intro y hy
      filter_upwards [hlocal y] with epsilon hepsilon
      rw [← hrank y.1 y.2]
      rw [MeasureTheory.integral_div]
      simpa [R, hf] using hepsilon
    have eventually_finset_all : ∀ (s : Finset K) {P : ℝ → K → Prop},
        (∀ y ∈ s, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), P epsilon y) →
        ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ y ∈ s, P epsilon y := by
      intro s P hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          filter_upwards [hs a (by simp), ih (fun y hy => hs y (by simp [hy]))]
            with epsilon hae hse
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hae
          · exact hse y hy
    have hall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ y ∈ t,
        ∫ z in R y, residualGaussianLikelihood data epsilon z / epsilon ^ q ∂mu ≤
          (2 * Real.pi) ^ ((q : ℝ) / 2) *
            (2 * ∫ z in actualZeroSlice data hclean y.1 ''
              closedBall
                (euclideanRankSelectedProductCoordinate data.forward hf y.1 y.1).snd (r y),
              actualLiveSliceWeight data prior (fun _ => 1) z ∂
                (Measure.euclideanHausdorffMeasure (Module.finrank ℝ
                  (fderiv ℝ (derivativeRangeResidual data.forward y.1) y.1).toLinearMap.ker))) := by
      exact eventually_finset_all t hlocalq
    filter_upwards [hall, self_mem_nhdsWithin] with epsilon he hepsilon
    have hnonneg : ∀ z, 0 ≤ residualGaussianLikelihood data epsilon z / epsilon ^ q := by
      intro z
      exact div_nonneg (Real.exp_nonneg _) (pow_nonneg hepsilon.le _)
    rw [← MeasureTheory.integral_div]
    apply (setIntegral_mono_set ((hintegrable epsilon).div_const _).integrableOn
      (ae_of_all (mu.restrict (⋃ y ∈ (t : Set K), R y)) hnonneg)
      (Filter.Eventually.of_forall fun z hz => hcover hz)).trans
    exact (integralOn_biUnion_finset_le_sum
      (fun z => residualGaussianLikelihood data epsilon z / epsilon ^ q)
      ((hintegrable epsilon).div_const _) hnonneg R hRmeas t).trans
      (Finset.sum_le_sum fun y hy => he y hy)

end
end VPSP.P2ActualCompactStratumCoreMass

#print axioms VPSP.P2ActualCompactStratumCoreMass.exists_finset_actualPhysicalChargeRectangles_eventually_core_mass_le_sum
