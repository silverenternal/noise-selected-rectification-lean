import Research.NoiseSelectedRectification.N2AffineWeightedPhysicalTail20260926

/-!
# Weighted bounded-observable affine tails

A bounded nonnegative observable can be carried through the affine weighted
physical tail estimate.  The observable bound is a caller premise; this atom
only performs the ENNReal domination and tail extraction and does not provide
physical transport or posterior identification.
-/
namespace VPSP.N2AffineWeightedObservableTail20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineConcreteFibrewiseFullCylinder20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N2AffineFinitePhysicalAllocationBudget20260926

noncomputable section

theorem exists_finset_weighted_observable_tail_lt_of_mass_bound
    {ι : Type*} [Countable ι]
    (weight mass obsMass H : ι → ℝ≥0∞) (B K δ : ℝ≥0∞)
    (hB : B ≠ ∞) (hK : K ≠ ∞) (hδ : 0 < δ)
    (hobs : ∀ i, obsMass i ≤ B * mass i)
    (hmass : ∀ i, mass i ≤ K * H i)
    (hsummable : (∑' i, weight i * H i) ≠ ∞) :
    ∃ head : Finset ι,
      (∑' i : {i // i ∉ head}, weight (i : ι) * obsMass (i : ι)) < δ := by
  have htotal : (∑' i, weight i * obsMass i) ≠ ∞ := by
    have hbound : (∑' i, weight i * obsMass i) ≤
        (B * K) * (∑' i, weight i * H i) := by
      calc
        (∑' i, weight i * obsMass i) ≤
            ∑' i, weight i * (B * mass i) :=
          ENNReal.tsum_le_tsum (fun i => mul_le_mul_left' (hobs i) _)
        _ ≤ ∑' i, weight i * (B * (K * H i)) := by
          apply ENNReal.tsum_le_tsum
          intro i
          calc
            weight i * (B * mass i) = (weight i * B) * mass i := by ac_rfl
            _ ≤ (weight i * B) * (K * H i) := mul_le_mul_left' (hmass i) _
            _ = weight i * (B * (K * H i)) := by ac_rfl
        _ = ∑' i, (B * K) * (weight i * H i) := by
          apply tsum_congr
          intro i
          ac_rfl
        _ = (B * K) * (∑' i, weight i * H i) := ENNReal.tsum_mul_left
    apply ne_top_of_le_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hK) hsummable
    · exact hbound
  have htendsto := ENNReal.tendsto_tsum_compl_atTop_zero htotal
  obtain ⟨head, hhead⟩ := (tendsto_order.1 htendsto).2 δ hδ |>.exists
  exact ⟨head, hhead⟩

/-- Affine specialization for a pointwise bounded nonnegative observable. -/
theorem exists_finset_weighted_affineObservable_tail_lt
    (q : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (weight : ℕ → ℝ≥0∞) (observable : ℕ → N1AffineConcreteFibrewiseFullCylinder20260924.PhysicalPlane → ℝ≥0∞)
    (B δ : ℝ≥0∞) (hB : B ≠ ∞) (hδ : 0 < δ)
    (hobs : ∀ n z, observable n z ≤ B)
    (hsummable : (∑' n, weight n * Measure.euclideanHausdorffMeasure 1
      (affineEncodedJointImage A hnonescape hne n)) ≠ ∞) :
    ∃ head : Finset ℕ,
      (∑' n : {n // n ∉ head}, weight (n : ℕ) *
        (∫⁻ z in affineConcreteFibrewisePhysicalCell q R A hnonescape hne (n : ℕ),
          observable (n : ℕ) z * affineExplicitFibrewisePhysicalWeight q z ∂volume)) < δ := by
  let mass : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in affineConcreteFibrewisePhysicalCell q R A hnonescape hne n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume
  let H : ℕ → ℝ≥0∞ := fun n => Measure.euclideanHausdorffMeasure 1
      (affineEncodedJointImage A hnonescape hne n)
  let obsMass : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in affineConcreteFibrewisePhysicalCell q R A hnonescape hne n,
      observable n z * affineExplicitFibrewisePhysicalWeight q z ∂volume
  have hmass : ∀ n, mass n ≤ affineUniformNormalDeterminantConstant R * H n := by
    intro n
    exact lintegral_affineConcreteFibrewisePhysicalCell_le_uniformConstant_mul_sameCrossImage
      q R hR A hnonescape hne n
  have hobsMass : ∀ n, obsMass n ≤ B * mass n := by
    intro n
    dsimp [obsMass, mass]
    calc
      (∫⁻ z in affineConcreteFibrewisePhysicalCell q R A hnonescape hne n,
          observable n z * affineExplicitFibrewisePhysicalWeight q z ∂volume) ≤
          ∫⁻ z in affineConcreteFibrewisePhysicalCell q R A hnonescape hne n,
            B * affineExplicitFibrewisePhysicalWeight q z ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [] with z
        exact mul_le_mul_right' (hobs n z) _
      _ = B * mass n := by rw [lintegral_const_mul _ (measurable_affineExplicitFibrewisePhysicalWeight q)]
  have h := exists_finset_weighted_observable_tail_lt_of_mass_bound
    weight mass obsMass H B (affineUniformNormalDeterminantConstant R) δ hB
    (ne_of_lt (affineUniformNormalDeterminantConstant_lt_top R)) hδ hobsMass hmass
    (by simpa [H] using hsummable)
  simpa [obsMass] using h

end
end VPSP.N2AffineWeightedObservableTail20260926

#print axioms VPSP.N2AffineWeightedObservableTail20260926.exists_finset_weighted_affineObservable_tail_lt
