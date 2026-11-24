import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedScaledDensity20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927

/-! Countable dominated convergence for the original canonical selected
isolated labels, starting from the rootwise physical scaled-density theorem. -/
namespace VPSP.N3PeriodicOriginalSelectedIsolatedRootScaleDCT20260927
open Filter MeasureTheory Set Topology
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1TwoNormalGaussianMass
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicOriginalSelectedIsolatedScaledDensity20260927
open VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
noncomputable section

def originalSelectedRootScaledMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) (i : ℕ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ,
      originalSelectedIsolatedScaledDensity hnonescape hne (periodicIsolatedIndex i) epsilon p ∂volume

theorem originalSelectedRootScaledMass_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (i : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      originalSelectedRootScaledMass hnonescape hne epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedSecondOrderCoefficient i)) := by
  have h := (originalSelectedIsolatedScaledDensity_integral_tendsto
    hnonescape hne i).const_mul (standardGaussianNormalizingConstant 2)
  have hcoeff : standardGaussianNormalizingConstant 2 *
      (∫ p : ℝ × ℝ, isolatedScaledLimitKernel
        (periodicIsolatedIndex i) p ∂volume) =
      isolatedSecondOrderCoefficient i := by
    rw [integral_isolatedScaledLimitKernel]
    unfold isolatedSecondOrderCoefficient standardGaussianNormalizingConstant
    norm_num
    field_simp [Real.pi_ne_zero]
  simpa only [originalSelectedRootScaledMass, hcoeff] using h

theorem originalSelectedRootScaledMass_nonneg
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) (i : ℕ) :
    0 ≤ originalSelectedRootScaledMass hnonescape hne epsilon i := by
  unfold originalSelectedRootScaledMass
  apply mul_nonneg (standardGaussianNormalizingConstant_pos 2).le
  apply integral_nonneg
  intro p
  exact originalSelectedIsolatedScaledDensity_nonneg hnonescape hne
    (periodicIsolatedIndex i) epsilon p

theorem originalSelectedRootScaledMass_le_majorant
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (i : ℕ) :
    originalSelectedRootScaledMass hnonescape hne epsilon i ≤
      isolatedAggregateMajorant i := by
  have hbound :
      (∫ p : ℝ × ℝ,
        originalSelectedIsolatedScaledDensity hnonescape hne (periodicIsolatedIndex i) epsilon p ∂volume) ≤
      ∫ p : ℝ × ℝ, isolatedScaledMajorant i p ∂volume := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun p => by
        exact originalSelectedIsolatedScaledDensity_nonneg hnonescape hne
          (periodicIsolatedIndex i) epsilon p
    · exact integrable_isolatedScaledMajorant i
    · exact Filter.Eventually.of_forall fun p => by
        exact originalSelectedIsolatedScaledDensity_le_majorant
          hnonescape hne i hepsilon p
  unfold originalSelectedRootScaledMass isolatedAggregateMajorant
  have hnorm : 0 ≤ standardGaussianNormalizingConstant 2 :=
    (standardGaussianNormalizingConstant_pos 2).le
  have hmul := mul_le_mul_of_nonneg_left hbound hnorm
  refine le_trans hmul ?_
  unfold isolatedScaledMajorant
  rw [integral_const_mul, integral_twoNormalGaussianProfile]
  norm_num
  have hroot : Real.sqrt Real.pi * Real.sqrt 2 *
      (Real.sqrt Real.pi * Real.sqrt 8) = 4 * Real.pi := by
    have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := by
      nlinarith [Real.sq_sqrt Real.pi_nonneg]
    have h28 : Real.sqrt (2 : ℝ) * Real.sqrt 8 = 4 := by
      rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    calc
      _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) *
          (Real.sqrt 2 * Real.sqrt 8) := by ring
      _ = 4 * Real.pi := by rw [hpi, h28]; ring
  rw [hroot]
  apply le_of_eq
  ring

/-- Countable root-scale DCT for the actual original selected indicator.
The coefficient equals the explicit atlas value because every literal
selected isolated root contains a full neighbourhood. -/
theorem originalSelectedRootScaledMass_tsum_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ => ∑' i : ℕ,
      originalSelectedRootScaledMass hnonescape hne epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 isolatedSecondOrderTotalCoefficient) := by
  unfold isolatedSecondOrderTotalCoefficient
  apply tendsto_tsum_of_dominated_convergence summable_isolatedAggregateMajorant
    (originalSelectedRootScaledMass_tendsto hnonescape hne)
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg
    (originalSelectedRootScaledMass_nonneg hnonescape hne epsilon i)]
  exact originalSelectedRootScaledMass_le_majorant hnonescape hne
    (ne_of_gt hepsilon) i

#print axioms originalSelectedRootScaledMass_tsum_tendsto

end
end VPSP.N3PeriodicOriginalSelectedIsolatedRootScaleDCT20260927
