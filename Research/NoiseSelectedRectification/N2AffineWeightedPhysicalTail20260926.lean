import Research.NoiseSelectedRectification.N2AffineFinitePhysicalAllocationBudget20260926

/-!
# Weighted affine physical tails

For the explicit affine allocation, the local same-cell estimate can be
combined with a caller-supplied summability certificate for the weighted
encoded `H¹` masses.  This produces one finite head with a uniformly small
weighted physical tail.  The summability certificate is intentionally an
explicit premise: the full tangent-axis reassembly may have infinite
`H¹`-mass, so no generic finite-budget claim is made here.
-/
namespace VPSP.N2AffineWeightedPhysicalTail20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineConcreteFibrewiseFullCylinder20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N2AffineFinitePhysicalAllocationBudget20260926
open scoped ENNReal

noncomputable section

/-- A weighted summability certificate for the encoded tangent owners yields a
    finite head whose weighted *physical* affine mass tail is uniformly small.
    The only geometric input is the proved affine same-cell estimate; weighted
    `H¹` summability remains a caller premise. -/
theorem exists_finset_weighted_affinePhysicalMass_tail_lt
    (q : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (weight : ℕ → ℝ≥0∞) (δ : ℝ≥0∞) (hδ : 0 < δ)
    (hsummable : (∑' n,
      weight n * Measure.euclideanHausdorffMeasure 1
        (affineEncodedJointImage A hnonescape hne n)) ≠ ∞) :
    ∃ head : Finset ℕ,
      (∑' n : {n // n ∉ head},
        weight (n : ℕ) *
          (∫⁻ z in affineConcreteFibrewisePhysicalCell q R A
            hnonescape hne (n : ℕ),
            affineExplicitFibrewisePhysicalWeight q z ∂volume)) < δ := by
  let K := affineUniformNormalDeterminantConstant R
  let H : ℕ → ℝ≥0∞ := fun n =>
    Measure.euclideanHausdorffMeasure 1
      (affineEncodedJointImage A hnonescape hne n)
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ z in affineConcreteFibrewisePhysicalCell q R A hnonescape hne n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume
  have hK : K ≠ ∞ := by
    exact ne_of_lt (affineUniformNormalDeterminantConstant_lt_top R)
  have hterm : ∀ n, M n ≤ K * H n := by
    intro n
    exact lintegral_affineConcreteFibrewisePhysicalCell_le_uniformConstant_mul_sameCrossImage
      q R hR A hnonescape hne n
  have hweighted_ne_top : (∑' n, weight n * M n) ≠ ∞ := by
    apply ne_top_of_le_ne_top
    · apply ENNReal.mul_ne_top hK hsummable
    · calc
        (∑' n, weight n * M n) ≤
            ∑' n, weight n * (K * H n) := by
          exact ENNReal.tsum_le_tsum (fun n =>
            mul_le_mul_left' (hterm n) (weight n))
        _ = ∑' n, K * (weight n * H n) := by
          apply tsum_congr
          intro n
          ac_rfl
        _ = K * (∑' n, weight n * H n) := by
          exact ENNReal.tsum_mul_left
  have htendsto := ENNReal.tendsto_tsum_compl_atTop_zero hweighted_ne_top
  obtain ⟨head, hhead⟩ := (tendsto_order.1 htendsto).2 δ hδ |>.exists
  refine ⟨head, ?_⟩
  simpa [M] using hhead

end
end VPSP.N2AffineWeightedPhysicalTail20260926

#print axioms VPSP.N2AffineWeightedPhysicalTail20260926.exists_finset_weighted_affinePhysicalMass_tail_lt
