import Research.NoiseSelectedRectification.N3PeriodicActualSelectedCellLikelihoodLimit20260927

/-! Countable reassembly of the literal periodic selected-cell zero-sheet
limit coefficients on the same original allocation. -/

namespace VPSP.N3PeriodicSelectedCoefficientAssembly20260927

open Set MeasureTheory Filter Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N3PeriodicActualSelectedCellRescaledDCT20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

def periodicSelectedZeroTraceRegion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | pairToPlane (p.1, 0) ∈
    nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n}

theorem measurableSet_periodicSelectedZeroTraceRegion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (periodicSelectedZeroTraceRegion hnonescape hne n) := by
  have hmap : Measurable (fun p : ℝ × ℝ => pairToPlane (p.1, 0)) :=
    contDiff_pairToPlane.continuous.measurable.comp
      (measurable_fst.prodMk measurable_const)
  exact (measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).preimage hmap

theorem pairwiseDisjoint_periodicSelectedZeroTraceRegion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint (periodicSelectedZeroTraceRegion hnonescape hne)) := by
  intro n m hnm
  exact ((pairwiseDisjoint_nearLevelCanonicalAllocatedCell
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) hnm).preimage
      (fun p : ℝ × ℝ => pairToPlane (p.1, 0))

/-- The actual selected zero traces cover every physical sheet point,
including at the isolated-branch intersections. -/
theorem iUnion_periodicSelectedZeroTraceRegion_eq_univ
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ n, periodicSelectedZeroTraceRegion hnonescape hne n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  have hzero : pairToPlane (p.1, 0) ∈ periodicNSRSSkeleton.zeroFibre := by
    rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion]
    refine Set.mem_iUnion.mpr ⟨Sum.inl (), ?_⟩
    change (planeToPair (pairToPlane (p.1, 0))).2 = 0
    simp [planeToPair_pairToPlane]
  have hregion := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hzero
  rcases Set.mem_iUnion.mp hregion with ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

def periodicSelectedPairLimitCharge
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : ℝ :=
  ∫ p : ℝ × ℝ,
    periodicActualSelectedZeroTraceIntegrand hnonescape hne n p ∂volume

/-- The literal countable selected-cell zero-trace charges sum to the
complete periodic sheet coefficient, with no assumed summability. -/
theorem hasSum_periodicSelectedPairLimitCharge_fullSheet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    HasSum (periodicSelectedPairLimitCharge hnonescape hne)
      (∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume) := by
  let B := periodicSelectedZeroTraceRegion hnonescape hne
  have hB : ∀ n, MeasurableSet (B n) :=
    measurableSet_periodicSelectedZeroTraceRegion hnonescape hne
  have hdisj : Pairwise (Function.onFun Disjoint B) :=
    pairwiseDisjoint_periodicSelectedZeroTraceRegion hnonescape hne
  have hsum := hasSum_integral_iUnion hB hdisj
    (integrable_periodicSheetRescaledLimitDensity.integrableOn)
  rw [iUnion_periodicSelectedZeroTraceRegion_eq_univ hnonescape hne,
    setIntegral_univ] at hsum
  have hfun : periodicSelectedPairLimitCharge hnonescape hne =
      fun n => ∫ p in B n, periodicSheetRescaledLimitDensity p ∂volume := by
    funext n
    change (∫ p : ℝ × ℝ, (B n).indicator periodicSheetRescaledLimitDensity p ∂volume) =
      ∫ p in B n, periodicSheetRescaledLimitDensity p ∂volume
    exact integral_indicator (hB n)
  rw [hfun]
  exact hsum

def periodicSelectedPriorLimitCharge
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    periodicSelectedPairLimitCharge hnonescape hne n

/-- The literal Gaussian-prior fixed-cell coefficients sum to the exact
leading coefficient of the full Euclidean evidence. -/
theorem hasSum_periodicSelectedPriorLimitCharge_fullEvidence
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    HasSum (periodicSelectedPriorLimitCharge hnonescape hne)
      (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume) := by
  change HasSum
    (fun n => standardGaussianNormalizingConstant 2 *
      periodicSelectedPairLimitCharge hnonescape hne n) _
  exact (hasSum_periodicSelectedPairLimitCharge_fullSheet hnonescape hne).mul_left
    (standardGaussianNormalizingConstant 2)

end
end VPSP.N3PeriodicSelectedCoefficientAssembly20260927

#print axioms VPSP.N3PeriodicSelectedCoefficientAssembly20260927.measurableSet_periodicSelectedZeroTraceRegion
#print axioms VPSP.N3PeriodicSelectedCoefficientAssembly20260927.pairwiseDisjoint_periodicSelectedZeroTraceRegion
#print axioms VPSP.N3PeriodicSelectedCoefficientAssembly20260927.iUnion_periodicSelectedZeroTraceRegion_eq_univ
#print axioms VPSP.N3PeriodicSelectedCoefficientAssembly20260927.hasSum_periodicSelectedPairLimitCharge_fullSheet
#print axioms VPSP.N3PeriodicSelectedCoefficientAssembly20260927.hasSum_periodicSelectedPriorLimitCharge_fullEvidence
