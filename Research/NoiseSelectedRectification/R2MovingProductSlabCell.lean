import Research.NoiseSelectedRectification.R2MovingNormalSlabCOV

/-!
# Measurable moving product slabs in one R2 inverse cell

The moving normal ball and the fixed tangent ball must live in the same
F-derived inverse-coordinate cell before the local COV identity can be used.
This atom makes that containment and the resulting Borel image explicit.  It
does not supply the COV/product-volume identity for the moving cell.
-/

namespace VPSP.R2MovingProductSlabCell

open Set Metric MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.R2MovingNormalSlabCOV

noncomputable section

/-- A common inverse-COV radius contains a fixed tangent ball times every
sufficiently small normal ball.  Both the transported coordinate slab and its
literal local-inverse image are Borel.  Thus these are the exact measurable
sets to which the same-cell Gaussian COV theorem may subsequently be applied.
No moving-slab COV formula is asserted here. -/
theorem exists_measurable_movingProductSlab_in_commonInverseCell
    {d m : Nat} {iota : Type*} [Countable iota]
    {data : NSRSFibreSkeleton d m iota} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : iota) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let chart := euclideanRankSelectedProductChart data.forward hf x
    ∃ s : Real, 0 < s ∧ ∃ epsilon0 : Real, 0 < epsilon0 ∧
      ∀ epsilon : Real, 0 < epsilon → epsilon ≤ epsilon0 →
        let C0 := closedBall p0.fst epsilon ×ˢ closedBall p0.snd s
        let C := WithLp.toLp 2 '' C0
        C ⊆ closedBall p0 (2 * s) ∧
        MeasurableSet C ∧
        MeasurableSet (Xi '' C) ∧
        (∀ q ∈ C, q ∈ chart.target ∧ Xi q = chart.symm q ∧ ContDiffAt Real 1 Xi q) := by
  dsimp only
  let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let chart := euclideanRankSelectedProductChart data.forward hf x
  obtain ⟨r, hr, _c, _hc, _L, hcommon⟩ :=
    exists_commonRadius_inverseCOV_densityFloor_likelihoodLower
      hclean howner prior alpha hx
  let s := r / 2
  refine ⟨s, half_pos hr, s, half_pos hr, ?_⟩
  intro epsilon hepsilon hsmall
  let C0 := closedBall p0.fst epsilon ×ˢ closedBall p0.snd s
  let C := WithLp.toLp 2 '' C0
  have hC0 : MeasurableSet C0 :=
    isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  have hC : MeasurableSet C := by
    simpa only [C, MeasurableEquiv.coe_toLp] using
      ((MeasurableEquiv.toLp 2
        ((fderiv Real data.forward x).toLinearMap.range ×
          (fderiv Real (derivativeRangeResidual data.forward x) x).toLinearMap.ker)).measurableSet_image.mpr hC0)
  have hinside : C ⊆ closedBall p0 r := by
    rintro q ⟨p, hp, rfl⟩
    exact VPSP.P2NSRSLocalEvidenceLower.mem_closedBall_of_coordinate_bounds p0
      (WithLp.toLp 2 p) hr.le (hp.1.trans hsmall) hp.2
  have htarget : C ⊆ chart.target := fun q hq => (hcommon q (hinside hq)).1
  have hagree : ∀ q ∈ C, Xi q = chart.symm q := fun q hq =>
    (hcommon q (hinside hq)).2.1
  have hc1 : ∀ q ∈ C, ContDiffAt Real 1 Xi q := fun q hq =>
    (hcommon q (hinside hq)).2.2.1
  refine ⟨?_, hC, ?_, ?_⟩
  · have hrs : 2 * s = r := by
      dsimp [s]
      ring
    rw [hrs]
    exact hinside
  · exact measurableSet_euclideanLocalInverse_image data hclean x C hC htarget hagree hc1
  · intro q hq
    exact ⟨htarget hq, hagree q hq, hc1 q hq⟩

end
end VPSP.R2MovingProductSlabCell

#print axioms VPSP.R2MovingProductSlabCell.exists_measurable_movingProductSlab_in_commonInverseCell
