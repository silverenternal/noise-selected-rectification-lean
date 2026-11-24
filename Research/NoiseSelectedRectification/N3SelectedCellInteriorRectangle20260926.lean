import Research.NoiseSelectedRectification.N3ActualCellPositiveRectangleCriterion20260926

/-!
# A local rectangle in the first actual selected cell

The first allocated cell meeting a specified zero-fibre point is genuine,
but its point may lie on the boundary of an earlier source.  A precise
finite predecessor-closure avoidance condition makes the point interior and
then continuity of the actual inverse supplies a small physical rectangle.
-/

namespace VPSP.N3SelectedCellInteriorRectangle20260926

open Set Metric Topology Filter MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSLocalEvidenceLower
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.P2ActualRectangleLimitPositive
open VPSP.P2ActualFullRectangleDCT
open VPSP.P2LinearProductRescaling

noncomputable section

/-- Every genuine zero-fibre point has a first selected cell containing it. -/
theorem exists_first_selectedCell_at_zeroPoint
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {x : NSRSAmbient d} (hx : x ∈ data.zeroFibre) :
    ∃ n : ℕ,
      x ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∧
      ∀ k < n, x ∉ nearLevelCanonicalAllocationSource data hclean howner hnonescape hne k := by
  have hcover := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne hx
  rcases Set.mem_iUnion.mp hcover with ⟨n, hn⟩
  refine ⟨n, hn, ?_⟩
  intro k hkn hk
  exact hn.2 (Set.mem_iUnion.mpr
    ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hkn, hk⟩⟩)

/-- A selected point avoids the boundary ambiguity exactly when it lies
outside the closures of all finitely many preceding source balls. -/
theorem selectedCell_mem_interior_of_avoids_predecessor_closures
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {x : NSRSAmbient d}
    (hsource : x ∈ nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n)
    (havoid : ∀ k < n,
      x ∉ closure (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne k)) :
    x ∈ interior (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) := by
  let U : ℕ → Set (NSRSAmbient d) :=
    nearLevelCanonicalAllocationSource data hclean howner hnonescape hne
  let V : Set (NSRSAmbient d) := U n \ ⋃ k ∈ (Finset.range n : Set ℕ), closure (U k)
  have hVopen : IsOpen V := by
    have hopen : IsOpen (U n) :=
      VPSP.P2NSRSNearLevelPhysicalAllocation.isOpen_nearLevelCanonicalSource
      data hclean howner hnonescape
      (nearLevelCanonicalAllocationCenters data hclean howner hnonescape hne n)
    change IsOpen (U n ∩ (⋃ k ∈ (Finset.range n : Set ℕ), closure (U k))ᶜ)
    exact IsOpen.inter hopen (((Finset.finite_toSet (Finset.range n)).isClosed_biUnion
      (fun k _ => isClosed_closure)).isOpen_compl)
  have hxV : x ∈ V := by
    refine ⟨hsource, ?_⟩
    intro h
    rcases Set.mem_iUnion.mp h with ⟨k, hk⟩
    rcases Set.mem_iUnion.mp hk with ⟨hkN, hxk⟩
    exact havoid k (Finset.mem_range.mp hkN) hxk
  have hVsub : V ⊆ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    intro h
    rcases Set.mem_iUnion.mp h with ⟨k, hk⟩
    rcases Set.mem_iUnion.mp hk with ⟨hkN, hyk⟩
    exact hy.2 (Set.mem_iUnion.mpr
      ⟨k, Set.mem_iUnion.mpr ⟨hkN, subset_closure hyk⟩⟩)
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hVopen.mem_nhds hxV) hVsub)

/-- Interior membership gives a positive but possibly smaller F-derived
physical rectangle in the same literal selected cell. -/
theorem exists_small_actualRectangle_subset_selectedCell_of_interior
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {x : NSRSAmbient d}
    (hx : x ∈ interior (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    ∃ r : ℝ, 0 < r ∧
      Xi '' (WithLp.ofLp ⁻¹' (closedBall p0.fst r ×ˢ closedBall p0.snd r)) ⊆
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  have hself : Xi p0 = x :=
    (hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
      data.forward hf x).localInverse_apply_image
  have hcont : ContinuousAt Xi p0 :=
    (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
      data.forward hf x).continuousAt
  have hpre : Xi ⁻¹' nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n ∈ 𝓝 p0 := by
    apply hcont.preimage_mem_nhds
    simpa only [hself] using mem_interior_iff_mem_nhds.mp hx
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨R / 4, by positivity, ?_⟩
  rintro z ⟨p, hp, rfl⟩
  have hpball : p ∈ ball p0 R := by
    change p.fst ∈ closedBall p0.fst (R / 4) ∧
      p.snd ∈ closedBall p0.snd (R / 4) at hp
    have hpclosed : p ∈ closedBall p0 (R / 2) := by
      apply mem_closedBall_of_coordinate_bounds p0 p (half_pos hR).le
      · convert Metric.mem_closedBall.mp hp.1 using 1; ring
      · convert Metric.mem_closedBall.mp hp.2 using 1; ring
    exact Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hpclosed).trans_lt (half_lt_self hR))
  exact hball hpball

/-- An interior point of the *actual* selected cell on a clean stratum gives
an eventual positive evidence floor.  The radius is chosen after the cell
interior and the owned COV radius, so it need not equal the preselected radius
in `N3ActualCellPositiveRectangleCriterion`. -/
theorem exists_selectedCell_positive_floor_of_interior_stratum_point
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (n : ℕ)
    (hinterior : x ∈ interior
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ data.normalRank x) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  let eRaw := e.trans eLp
  obtain ⟨rI, hrI, hinsideI⟩ :=
    exists_small_actualRectangle_subset_selectedCell_of_interior
      data hclean howner hnonescape hne n hinterior
  obtain ⟨rG, hrG, hgeom, _, _, _⟩ :=
    exists_actualRectangle_positive_integrable_limit hclean howner prior alpha hx
  let r := min rI rG
  have hr : 0 < r := lt_min hrI hrG
  let C0 := closedBall p0.fst r ×ˢ closedBall p0.snd r
  let C := eLp ⁻¹' C0
  have hC0 : MeasurableSet C0 :=
    isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  have hC : MeasurableSet C := hC0.preimage eLp.continuous.measurable
  have hsubG : C0 ⊆ closedBall p0.fst rG ×ˢ closedBall p0.snd rG :=
    prod_mono (closedBall_subset_closedBall (min_le_right _ _))
      (closedBall_subset_closedBall (min_le_right _ _))
  have hsubI : C0 ⊆ closedBall p0.fst rI ×ˢ closedBall p0.snd rI :=
    prod_mono (closedBall_subset_closedBall (min_le_left _ _))
      (closedBall_subset_closedBall (min_le_left _ _))
  have hinside : Xi '' C ⊆ nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n := by
    have hCsub : C ⊆ WithLp.ofLp ⁻¹'
        (closedBall p0.fst rI ×ˢ closedBall p0.snd rI) :=
      fun p hp => hsubI hp
    exact (Set.image_mono hCsub).trans hinsideI
  have htarget : C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) (hsubG hp)).1
  have hagree : ∀ p ∈ C, Xi p =
      (euclideanRankSelectedProductChart data.forward hf x).symm p := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) (hsubG hp)).2.1
  have hc1 : ∀ p ∈ C, ContDiffAt ℝ 1 Xi p := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) (hsubG hp)).2.2
  obtain ⟨cRaw, hcRaw, epsilon0, hepsilon0, hraw⟩ :=
    exists_rawRectangle_integral_lower hclean howner prior alpha hx hr
      (fun p hp => hc1 (WithLp.toLp 2 p) hp)
  have hphysical (epsilon : ℝ) :
      (∫ z in Xi '' C, residualGaussianLikelihood data epsilon z ∂mu) =
        (linearProductHaarFactor eRaw : ℝ) *
          ∫ p in C0, actualRawMultiplier hclean prior x p *
            residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p)) := by
    let f : RawCoordinate data x → ℝ := fun p =>
      actualRawMultiplier hclean prior x p *
        residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p))
    have hcov :=
      integralOn_euclideanLocalInverse_image_residualGaussianLikelihood_eq_gaussianCOV
        hclean prior x C hC htarget hagree hc1 epsilon
    have hpoint (w : NSRSAmbient d) : f (eRaw w) =
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w))) := by
      change (|(fderiv ℝ (fun v => Xi (e v))
        (e.symm (WithLp.toLp 2 (eRaw w)))).det| *
          (prior.normalizingConstant * data.gaussianWeight
            (Xi (WithLp.toLp 2 (eRaw w))))) *
        residualGaussianLikelihood data epsilon
          (Xi (WithLp.toLp 2 (eRaw w))) = _
      change (|(fderiv ℝ (fun v => Xi (e v)) (e.symm (e w))).det| *
        (prior.normalizingConstant * data.gaussianWeight (Xi (e w)))) *
        residualGaussianLikelihood data epsilon (Xi (e w)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply, mul_assoc]
    calc
      (∫ z in Xi '' C, residualGaussianLikelihood data epsilon z ∂mu) =
          ∫ w in eRaw ⁻¹' C0, f (eRaw w) := by
            rw [hcov]
            simp_rw [hpoint]
            rfl
      _ = (linearProductHaarFactor eRaw : ℝ) *
          ∫ p in C0, actualRawMultiplier hclean prior x p *
            residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p)) := by
            simpa only [f, Measure.volume_eq_prod] using
              setIntegral_preimage_linearProduct eRaw C0 f
  have hfactor : 0 < (linearProductHaarFactor eRaw : ℝ) := by
    exact_mod_cast linearProductHaarFactor_pos eRaw
  refine ⟨(linearProductHaarFactor eRaw : ℝ) * cRaw,
    mul_pos hfactor hcRaw, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hepsilon0)] with epsilon hepsilon hsmall
  have hlike : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
      (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hepsilon
  have hmono : (∫ z in Xi '' C,
      residualGaussianLikelihood data epsilon z ∂mu) ≤
      ∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon z ∂mu :=
    setIntegral_mono_set hlike.integrableOn
      (Eventually.of_forall fun z => Real.exp_nonneg _)
      (Eventually.of_forall hinside)
  have hrawFloor := hraw epsilon hepsilon hsmall.le
  have hrectangle :
      ((linearProductHaarFactor eRaw : ℝ) * cRaw) * epsilon ^ data.normalRank x ≤
      ∫ z in Xi '' C, residualGaussianLikelihood data epsilon z ∂mu := by
    rw [hphysical epsilon]
    calc
      ((linearProductHaarFactor eRaw : ℝ) * cRaw) * epsilon ^ data.normalRank x =
          (linearProductHaarFactor eRaw : ℝ) *
            (cRaw * epsilon ^ data.normalRank x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrawFloor hfactor.le
  have hcellFloor := hrectangle.trans hmono
  exact (le_div_iff₀ (pow_pos hepsilon _)).mpr hcellFloor

/-- A zero-stratum point in the first source needs no predecessor condition:
the first literal selected cell is open at that point and has a positive
rank-order evidence floor. -/
theorem exists_first_selectedCell_positive_floor_of_zero_stratum_incidence
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (hfirst : x ∈ nearLevelCanonicalAllocationSource
      data hclean howner hnonescape hne 0) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ (∫ z in nearLevelCanonicalAllocatedCell
          data hclean howner hnonescape hne 0,
          residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ data.normalRank x) := by
  have hinterior := selectedCell_mem_interior_of_avoids_predecessor_closures
    data hclean howner hnonescape hne 0 hfirst (by simp)
  exact exists_selectedCell_positive_floor_of_interior_stratum_point
    hclean howner hnonescape hne prior alpha hx 0 hinterior

/-- The exact F-side incidence premise for one selected cell: a stratum
point belongs to its source and avoids the closures of all predecessor
sources.  This entails existence of a genuine positive-floor cell. -/
theorem exists_selectedCell_positive_floor_of_clean_source_incidence
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (hincidence : ∃ n : ℕ,
      x ∈ nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n ∧
      ∀ k < n, x ∉ closure
        (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne k)) :
    ∃ n : ℕ, ∃ c : ℝ, 0 < c ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ (∫ z in nearLevelCanonicalAllocatedCell
          data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ data.normalRank x) := by
  obtain ⟨n, hsource, havoid⟩ := hincidence
  have hinterior := selectedCell_mem_interior_of_avoids_predecessor_closures
    data hclean howner hnonescape hne n hsource havoid
  exact ⟨n, exists_selectedCell_positive_floor_of_interior_stratum_point
    hclean howner hnonescape hne prior alpha hx n hinterior⟩

end
end VPSP.N3SelectedCellInteriorRectangle20260926

#print axioms VPSP.N3SelectedCellInteriorRectangle20260926.exists_first_selectedCell_at_zeroPoint
#print axioms VPSP.N3SelectedCellInteriorRectangle20260926.selectedCell_mem_interior_of_avoids_predecessor_closures
#print axioms VPSP.N3SelectedCellInteriorRectangle20260926.exists_small_actualRectangle_subset_selectedCell_of_interior
#print axioms VPSP.N3SelectedCellInteriorRectangle20260926.exists_selectedCell_positive_floor_of_interior_stratum_point
#print axioms VPSP.N3SelectedCellInteriorRectangle20260926.exists_first_selectedCell_positive_floor_of_zero_stratum_incidence
#print axioms VPSP.N3SelectedCellInteriorRectangle20260926.exists_selectedCell_positive_floor_of_clean_source_incidence
