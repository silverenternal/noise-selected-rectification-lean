import Research.NoiseSelectedRectification.P2PeriodicIsolatedCrossCellRedistribution

/-!
# Countable cross-cell redistribution for periodic isolated tubes

The periodic isolated family has literal normal-first product cells and a
one-owner base charge.  This module performs the countable analytic
reassembly: physical disjointness gives an exact `lintegral_iUnion`, while a
summable weighted base budget controls the full countable union.  No
finite-head limiting argument or unproved source-index saturation is used.
-/

namespace VPSP.P2PeriodicIsolatedCountableCrossCellRedistribution

open MeasureTheory Set
open scoped BigOperators ENNReal
open VPSP.P2PeriodicIsolatedCrossCellRedistribution

noncomputable section

/-- Exact reassembly and a countable physical bound for the periodic isolated
family.  The only global analytic input is the explicitly displayed
summability of the literal base charges. -/
theorem lintegralOn_iUnion_periodicIsolatedPieces_eq_and_le
    {mu nu : Measure ℝ} [SFinite mu] [SFinite nu]
    (weight : ℝ × ℝ → ℝ≥0∞) (normalEnvelope baseWeight : ℝ → ℝ≥0∞)
    (henvelope : ∀ i, ∀ q ∈ periodicIsolatedNormalFirstPiece i,
      weight q ≤ normalEnvelope q.1 * baseWeight q.2)
    (hnormal_measurable : Measurable normalEnvelope)
    (hbase_measurable : Measurable baseWeight)
    (normalCharge : ℝ≥0∞)
    (hnormalCharge : (∫⁻ a in periodicIsolatedCommonNormalWindow,
      normalEnvelope a ∂mu) ≤ normalCharge) :
    (∫⁻ q in ⋃ i, periodicIsolatedNormalFirstPiece i, weight q ∂(mu.prod nu)) =
        ∑' i, ∫⁻ q in periodicIsolatedNormalFirstPiece i, weight q ∂(mu.prod nu) ∧
    (∫⁻ q in ⋃ i, periodicIsolatedNormalFirstPiece i, weight q ∂(mu.prod nu)) ≤
        normalCharge * ∑' i,
          ∫⁻ t in periodicIsolatedBasePortion i, baseWeight t ∂nu := by
  constructor
  · rw [lintegral_iUnion measurableSet_periodicIsolatedNormalFirstPiece
      periodicIsolatedNormalFirstPiece_pairwise_disjoint]
  · rw [lintegral_iUnion measurableSet_periodicIsolatedNormalFirstPiece
      periodicIsolatedNormalFirstPiece_pairwise_disjoint]
    calc
      (∑' i, ∫⁻ q in periodicIsolatedNormalFirstPiece i, weight q ∂(mu.prod nu)) ≤
          ∑' i, normalCharge *
            (∫⁻ t in periodicIsolatedBasePortion i, baseWeight t ∂nu) := by
        apply ENNReal.tsum_le_tsum
        intro i
        simpa using lintegralOn_finite_periodicIsolatedPieces_le_ownerCharges
          ({i} : Finset ℕ) weight normalEnvelope baseWeight
          (by
            intro j hj q hq
            exact henvelope j q hq)
          hnormal_measurable hbase_measurable normalCharge hnormalCharge
      _ = normalCharge * ∑' i,
          ∫⁻ t in periodicIsolatedBasePortion i, baseWeight t ∂nu :=
        ENNReal.tsum_mul_left

/-- A named summable owner-budget turns the countable exact reassembly into a
single global physical tail bound. -/
theorem lintegralOn_iUnion_periodicIsolatedPieces_le_of_tsum_base_budget
    {mu nu : Measure ℝ} [SFinite mu] [SFinite nu]
    (weight : ℝ × ℝ → ℝ≥0∞) (normalEnvelope baseWeight : ℝ → ℝ≥0∞)
    (henvelope : ∀ i, ∀ q ∈ periodicIsolatedNormalFirstPiece i,
      weight q ≤ normalEnvelope q.1 * baseWeight q.2)
    (hnormal_measurable : Measurable normalEnvelope)
    (hbase_measurable : Measurable baseWeight)
    (normalCharge baseBudget : ℝ≥0∞)
    (hnormalCharge : (∫⁻ a in periodicIsolatedCommonNormalWindow,
      normalEnvelope a ∂mu) ≤ normalCharge)
    (hbaseBudget : (∑' i,
      ∫⁻ t in periodicIsolatedBasePortion i, baseWeight t ∂nu) ≤ baseBudget) :
    ∫⁻ q in ⋃ i, periodicIsolatedNormalFirstPiece i, weight q ∂(mu.prod nu) ≤
      normalCharge * baseBudget := by
  exact le_trans
    (lintegralOn_iUnion_periodicIsolatedPieces_eq_and_le weight normalEnvelope baseWeight
      henvelope hnormal_measurable hbase_measurable normalCharge hnormalCharge).2
    (mul_le_mul_right hbaseBudget normalCharge)


/-- Every shifted periodic isolated tail reassembles exactly and is bounded by
its corresponding shifted summable base charge.  Thus a caller can prove a
vanishing physical tail by proving the displayed scalar base-tail tends to
zero; no exchange of an unverified allocation limit is hidden here. -/
theorem lintegralOn_iUnion_shift_periodicIsolatedPieces_eq_and_le
    {mu nu : Measure ℝ} [SFinite mu] [SFinite nu]
    (weight : ℝ × ℝ → ℝ≥0∞) (normalEnvelope baseWeight : ℝ → ℝ≥0∞)
    (henvelope : ∀ i, ∀ q ∈ periodicIsolatedNormalFirstPiece i,
      weight q ≤ normalEnvelope q.1 * baseWeight q.2)
    (hnormal_measurable : Measurable normalEnvelope)
    (hbase_measurable : Measurable baseWeight)
    (normalCharge : ℝ≥0∞)
    (hnormalCharge : (∫⁻ a in periodicIsolatedCommonNormalWindow,
      normalEnvelope a ∂mu) ≤ normalCharge) (N : ℕ) :
    (∫⁻ q in ⋃ i, periodicIsolatedNormalFirstPiece (i + N), weight q ∂(mu.prod nu)) =
        ∑' i, ∫⁻ q in periodicIsolatedNormalFirstPiece (i + N), weight q ∂(mu.prod nu) ∧
    (∫⁻ q in ⋃ i, periodicIsolatedNormalFirstPiece (i + N), weight q ∂(mu.prod nu)) ≤
        normalCharge * ∑' i,
          ∫⁻ t in periodicIsolatedBasePortion (i + N), baseWeight t ∂nu := by
  have hshift_disjoint : Pairwise (Function.onFun Disjoint fun i : ℕ =>
      periodicIsolatedNormalFirstPiece (i + N)) := by
    intro i j hij
    apply periodicIsolatedNormalFirstPiece_pairwise_disjoint
    intro h
    exact hij (Nat.add_right_cancel h)
  constructor
  · rw [lintegral_iUnion (fun i => measurableSet_periodicIsolatedNormalFirstPiece (i + N))
      hshift_disjoint]
  · rw [lintegral_iUnion (fun i => measurableSet_periodicIsolatedNormalFirstPiece (i + N))
      hshift_disjoint]
    calc
      (∑' i, ∫⁻ q in periodicIsolatedNormalFirstPiece (i + N), weight q ∂(mu.prod nu)) ≤
          ∑' i, normalCharge *
            (∫⁻ t in periodicIsolatedBasePortion (i + N), baseWeight t ∂nu) := by
        apply ENNReal.tsum_le_tsum
        intro i
        simpa using lintegralOn_finite_periodicIsolatedPieces_le_ownerCharges
          ({i + N} : Finset ℕ) weight normalEnvelope baseWeight
          (by
            intro j hj q hq
            exact henvelope j q hq)
          hnormal_measurable hbase_measurable normalCharge hnormalCharge
      _ = normalCharge * ∑' i,
          ∫⁻ t in periodicIsolatedBasePortion (i + N), baseWeight t ∂nu :=
        ENNReal.tsum_mul_left

/-- A scalar shifted base-tail estimate transfers directly to the literal
physical shifted tail. -/
theorem lintegralOn_iUnion_shift_periodicIsolatedPieces_le_of_tsum_base_budget
    {mu nu : Measure ℝ} [SFinite mu] [SFinite nu]
    (weight : ℝ × ℝ → ℝ≥0∞) (normalEnvelope baseWeight : ℝ → ℝ≥0∞)
    (henvelope : ∀ i, ∀ q ∈ periodicIsolatedNormalFirstPiece i,
      weight q ≤ normalEnvelope q.1 * baseWeight q.2)
    (hnormal_measurable : Measurable normalEnvelope)
    (hbase_measurable : Measurable baseWeight)
    (normalCharge : ℝ≥0∞)
    (hnormalCharge : (∫⁻ a in periodicIsolatedCommonNormalWindow,
      normalEnvelope a ∂mu) ≤ normalCharge)
    (N : ℕ) (baseTailBudget : ℝ≥0∞)
    (hbaseTailBudget : (∑' i,
      ∫⁻ t in periodicIsolatedBasePortion (i + N), baseWeight t ∂nu) ≤ baseTailBudget) :
    ∫⁻ q in ⋃ i, periodicIsolatedNormalFirstPiece (i + N), weight q ∂(mu.prod nu) ≤
      normalCharge * baseTailBudget := by
  exact le_trans
    (lintegralOn_iUnion_shift_periodicIsolatedPieces_eq_and_le weight normalEnvelope baseWeight
      henvelope hnormal_measurable hbase_measurable normalCharge hnormalCharge N).2
    (mul_le_mul_right hbaseTailBudget normalCharge)

end
end VPSP.P2PeriodicIsolatedCountableCrossCellRedistribution

#print axioms
  VPSP.P2PeriodicIsolatedCountableCrossCellRedistribution.lintegralOn_iUnion_periodicIsolatedPieces_eq_and_le
#print axioms
  VPSP.P2PeriodicIsolatedCountableCrossCellRedistribution.lintegralOn_iUnion_periodicIsolatedPieces_le_of_tsum_base_budget
#print axioms
  VPSP.P2PeriodicIsolatedCountableCrossCellRedistribution.lintegralOn_iUnion_shift_periodicIsolatedPieces_eq_and_le
#print axioms
  VPSP.P2PeriodicIsolatedCountableCrossCellRedistribution.lintegralOn_iUnion_shift_periodicIsolatedPieces_le_of_tsum_base_budget
