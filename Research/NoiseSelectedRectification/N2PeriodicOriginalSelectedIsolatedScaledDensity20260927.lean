import Research.NoiseSelectedRectification.N1PeriodicCanonicalIsolatedRootWindowOwnership20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927

/-! Rootwise dominated convergence for the scaled Gaussian kernel with the
indicator of the literal original selected isolated-label subunion. -/

namespace VPSP.N2PeriodicOriginalSelectedIsolatedScaledDensity20260927

open Filter Set MeasureTheory Topology
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N1PeriodicCanonicalIsolatedRootWindowOwnership20260927
open VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927

noncomputable section

def originalSelectedIsolatedScaledDensity
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (k : ℤ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (originalSelectedIsolatedLabelUnion hnonescape hne).indicator
    (fun _ : Plane => isolatedScaledDensity k epsilon p)
      (pairToPlane (periodicIsolatedTubeCoordinate k
        (epsilon * p.1, epsilon * p.2)))

theorem originalSelectedIsolatedScaledDensity_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (k : ℤ) (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ =>
      originalSelectedIsolatedScaledDensity hnonescape hne k epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedScaledLimitKernel k p)) := by
  have hevent := originalSelectedIsolatedLabel_scaledIndicator_eventually_one
    hnonescape hne k p
  have heq : (fun epsilon : ℝ =>
      originalSelectedIsolatedScaledDensity hnonescape hne k epsilon p) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun epsilon => isolatedScaledDensity k epsilon p) := by
    filter_upwards [hevent] with epsilon hepsilon
    simp [originalSelectedIsolatedScaledDensity,
      Set.indicator_of_mem hepsilon]
  exact (isolatedScaledDensity_tendsto k p).congr' heq.symm

theorem originalSelectedIsolatedScaledDensity_nonneg
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (k : ℤ) (epsilon : ℝ) (p : ℝ × ℝ) :
    0 ≤ originalSelectedIsolatedScaledDensity hnonescape hne k epsilon p := by
  unfold originalSelectedIsolatedScaledDensity
  by_cases hp : pairToPlane (periodicIsolatedTubeCoordinate k
      (epsilon * p.1, epsilon * p.2)) ∈
      originalSelectedIsolatedLabelUnion hnonescape hne
  · simpa [Set.indicator_of_mem hp] using
      isolatedScaledDensity_nonneg k epsilon p
  · simp [Set.indicator_of_notMem hp]

theorem originalSelectedIsolatedScaledDensity_le_majorant
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (i : ℕ) {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (p : ℝ × ℝ) :
    originalSelectedIsolatedScaledDensity hnonescape hne
      (periodicIsolatedIndex i) epsilon p ≤ isolatedScaledMajorant i p := by
  unfold originalSelectedIsolatedScaledDensity
  by_cases hp : pairToPlane (periodicIsolatedTubeCoordinate
      (periodicIsolatedIndex i) (epsilon * p.1, epsilon * p.2)) ∈
      originalSelectedIsolatedLabelUnion hnonescape hne
  · simpa [Set.indicator_of_mem hp] using
      isolatedScaledDensity_le_majorant i hepsilon p
  · rw [Set.indicator_of_notMem hp]
    exact (isolatedScaledDensity_nonneg _ _ _).trans
      (isolatedScaledDensity_le_majorant i hepsilon p)

theorem originalSelectedIsolatedScaledDensity_aestronglyMeasurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (k : ℤ) (epsilon : ℝ) :
    AEStronglyMeasurable
      (originalSelectedIsolatedScaledDensity hnonescape hne k epsilon)
      volume := by
  let f : ℝ × ℝ → Plane := fun p =>
    pairToPlane (periodicIsolatedTubeCoordinate k
      (epsilon * p.1, epsilon * p.2))
  have hf : Measurable f := by
    have hc : Continuous (fun p : ℝ × ℝ =>
        pairToPlaneLinear ((k : ℝ) + epsilon * p.1, 1 + epsilon * p.2)) :=
      pairToPlaneLinear.continuous.comp (by fun_prop)
    exact (by simpa only [f, periodicIsolatedTubeCoordinate,
      pairToPlaneLinear_apply, Prod.fst, Prod.snd] using hc.measurable)
  have hset : MeasurableSet (f ⁻¹'
      originalSelectedIsolatedLabelUnion hnonescape hne) :=
    (measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne).preimage hf
  change AEStronglyMeasurable
    ((f ⁻¹' originalSelectedIsolatedLabelUnion hnonescape hne).indicator
      (isolatedScaledDensity k epsilon)) volume
  exact (aestronglyMeasurable_isolatedScaledDensity k epsilon).indicator hset

theorem originalSelectedIsolatedScaledDensity_integral_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (i : ℕ) :
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ,
      originalSelectedIsolatedScaledDensity hnonescape hne
        (periodicIsolatedIndex i) epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        isolatedScaledLimitKernel (periodicIsolatedIndex i) p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence (isolatedScaledMajorant i)
  · exact Filter.Eventually.of_forall fun epsilon =>
      originalSelectedIsolatedScaledDensity_aestronglyMeasurable
        hnonescape hne _ _
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (originalSelectedIsolatedScaledDensity_nonneg hnonescape hne _ _ _)]
      exact originalSelectedIsolatedScaledDensity_le_majorant
        hnonescape hne i (ne_of_gt hepsilon) p
  · exact integrable_isolatedScaledMajorant i
  · exact Filter.Eventually.of_forall fun p =>
      originalSelectedIsolatedScaledDensity_tendsto hnonescape hne _ p

#print axioms originalSelectedIsolatedScaledDensity_tendsto
#print axioms originalSelectedIsolatedScaledDensity_integral_tendsto

end
end VPSP.N2PeriodicOriginalSelectedIsolatedScaledDensity20260927
