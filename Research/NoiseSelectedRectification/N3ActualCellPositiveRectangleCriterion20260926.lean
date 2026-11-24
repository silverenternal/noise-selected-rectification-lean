import Research.NoiseSelectedRectification.P2ActualPhysicalRectanglePositiveLimit
import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail

/-!
# An F-side positive rectangle inside an actual promoted cell

The local normal-coordinate DCT already produces a positive limit for an
F-derived physical rectangle.  Containment of that rectangle in one literal
promoted allocation cell is the remaining geometric premise.  Under this
premise the same cell has an eventual positive lower floor; if its rescaled
integral converges, its limit is necessarily positive.  Neither assertion
identifies the rectangle with a cell or asserts cell convergence.
-/

namespace VPSP.N3ActualCellPositiveRectangleCriterion20260926

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2ActualPhysicalRectanglePositiveLimit
open VPSP.P2LinearProductRescaling

noncomputable section

/-- The F-derived positive rectangle supplies an actual-cell lower floor as
soon as its inclusion in the fixed promoted cell has been established. -/
theorem exists_actualCell_rescaled_floor_of_positiveRectangle_subset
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
    (hinside :
      let r := Classical.choose
        (exists_actualPhysicalRectangle_positive_mass_limit hclean howner prior alpha hx)
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) ''
        (WithLp.ofLp ⁻¹'
          (closedBall (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst r ×ˢ
           closedBall (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).snd r)) ⊆
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon z ∂mu) /
          epsilon ^ data.normalRank x) ∧
      (∀ K : ℝ, Tendsto (fun epsilon : ℝ =>
        (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon z ∂mu) /
          epsilon ^ data.normalRank x) (𝓝[>] (0 : ℝ)) (𝓝 K) → 0 < K) := by
  let hF := exists_actualPhysicalRectangle_positive_mass_limit hclean howner prior alpha hx
  let r := Classical.choose hF
  obtain ⟨hr, hL, hlimit⟩ := Classical.choose_spec hF
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  change Xi '' (WithLp.ofLp ⁻¹'
      (closedBall p0.fst r ×ˢ closedBall p0.snd r)) ⊆
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n at hinside
  let L := (linearProductHaarFactor eRaw : ℝ) *
    VPSP.P2ActualFullRectangleDCT.actualRectangleLimit hclean prior x r
  have hpos : 0 < L := by simpa only [L, eRaw] using hL
  have ht : Tendsto (fun epsilon : ℝ =>
      (∫ z in Xi '' (WithLp.ofLp ⁻¹'
        (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
          residualGaussianLikelihood data epsilon z ∂mu) /
        epsilon ^ data.normalRank x) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [Xi, p0, eRaw, L] using hlimit
  have hnear : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      L / 2 ≤ (∫ z in Xi '' (WithLp.ofLp ⁻¹'
        (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
          residualGaussianLikelihood data epsilon z ∂mu) /
        epsilon ^ data.normalRank x :=
    (ht.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))).mono
      (fun _ h => h.le)
  refine ⟨L / 2, half_pos hpos, ?_, ?_⟩
  · filter_upwards [hnear, self_mem_nhdsWithin] with epsilon hfloor hepsilon
    have hlike : Integrable (residualGaussianLikelihood data epsilon) mu := by
      rw [residualGaussianLikelihood_eq_energyGapLikelihood]
      exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
        (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hepsilon
    have hmono : (∫ z in Xi '' (WithLp.ofLp ⁻¹'
        (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
          residualGaussianLikelihood data epsilon z ∂mu) ≤
        ∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon z ∂mu := by
      exact setIntegral_mono_set hlike.integrableOn
        (Eventually.of_forall fun z => Real.exp_nonneg _)
        (Eventually.of_forall hinside)
    exact hfloor.trans (div_le_div_of_nonneg_right hmono (pow_nonneg hepsilon.le _))
  · intro K hK
    have hfloor : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        L / 2 ≤ (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon z ∂mu) /
          epsilon ^ data.normalRank x := by
      filter_upwards [hnear, self_mem_nhdsWithin] with epsilon hrect hepsilon
      have hlike : Integrable (residualGaussianLikelihood data epsilon) mu := by
        rw [residualGaussianLikelihood_eq_energyGapLikelihood]
        exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
          (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hepsilon
      have hmono : (∫ z in Xi '' (WithLp.ofLp ⁻¹'
          (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
            residualGaussianLikelihood data epsilon z ∂mu) ≤
          ∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
            residualGaussianLikelihood data epsilon z ∂mu := by
        exact setIntegral_mono_set hlike.integrableOn
          (Eventually.of_forall fun z => Real.exp_nonneg _)
          (Eventually.of_forall hinside)
      exact hrect.trans (div_le_div_of_nonneg_right hmono (pow_nonneg hepsilon.le _))
    exact lt_of_lt_of_le (half_pos hpos) (ge_of_tendsto hK hfloor)

end
end VPSP.N3ActualCellPositiveRectangleCriterion20260926

#print axioms VPSP.N3ActualCellPositiveRectangleCriterion20260926.exists_actualCell_rescaled_floor_of_positiveRectangle_subset
