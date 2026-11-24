import Research.NoiseSelectedRectification.N2AffineZeroCoverCoefficient20260927
import Research.NoiseSelectedRectification.N2AffineZeroCoverPosteriorTail20260927
import Research.NoiseSelectedRectification.N2MassConservationFiniteHeadTail20260927
import Research.NoiseSelectedRectification.N3AffineActualFullEvidenceLimit20260926

/-! Same-allocation mass conservation and limiting Gaussian mixture for the
independent original canonical zero-cover cells. -/

namespace VPSP.N2AffineZeroCoverLimitMixture20260927

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSGlobalPhysicalCover
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N2AffineZeroCoverCanonicalAllocation20260927
open VPSP.N2AffineZeroCoverCoefficient20260927
open VPSP.N2AffineZeroCoverPosteriorTail20260927
open VPSP.N2MassConservationFiniteHeadTail20260927
open VPSP.N3AffineActualFullEvidenceLimit20260926
open VPSP.N3AffineActualPosteriorPhysicalLaw20260926
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility

noncomputable section

/-- Conservation of the exact full-evidence coefficient and the fixed-cell
coefficients gives a finite-head mass identity on the same zero-cover cells. -/
theorem exists_eventual_zeroCover_fullEvidence_sub_cellHead_lt
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z : NSRSAmbient 2,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon -
      ∑ n ∈ Finset.range N,
        (∫ z in globalCanonicalAllocatedCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n,
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
            ∂affineSheetStandardGaussianPrior) / epsilon < eta := by
  exact exists_eventual_finiteHead_error_lt_of_mass_conservation
    (𝓝[>] (0 : ℝ))
    (fun n epsilon =>
      (∫ z in globalCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
    (fun epsilon =>
      (∫ z : NSRSAmbient 2,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
    zeroCoverCoefficient 1
    tendsto_affine_actualFullEvidence_div_epsilon_eq_one
    tendsto_zeroCover_actualCell_likelihood_div_epsilon
    hasSum_zeroCoverCoefficient_one heta

/-- Absolute finite-head mass conservation for the same original
zero-cover cells. -/
theorem exists_eventual_zeroCover_fullEvidence_cellHead_dist_lt
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      dist
        ((∫ z : NSRSAmbient 2,
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
            ∂affineSheetStandardGaussianPrior) / epsilon)
        (∑ n ∈ Finset.range N,
          (∫ z in globalCanonicalAllocatedCell affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n,
            residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
              ∂affineSheetStandardGaussianPrior) / epsilon) < eta := by
  exact exists_eventual_finiteHead_dist_lt_of_mass_conservation
    (𝓝[>] (0 : ℝ))
    (fun n epsilon =>
      (∫ z in globalCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
    (fun epsilon =>
      (∫ z : NSRSAmbient 2,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
    zeroCoverCoefficient 1
    tendsto_affine_actualFullEvidence_div_epsilon_eq_one
    tendsto_zeroCover_actualCell_likelihood_div_epsilon
    hasSum_zeroCoverCoefficient_one heta

/-- The limiting tangent mixture uses the exact zero-normal sections of the
original zero-cover allocation; its component masses are the cell
coefficients. -/
def zeroCoverTangentMixture : Measure ℝ :=
  Measure.sum (fun n => (gaussianReal 0 1).restrict (zeroCoverTangentSection n))

theorem zeroCoverTangentMixture_eq_gaussian :
    zeroCoverTangentMixture = gaussianReal 0 1 := by
  apply Measure.ext
  intro S hS
  rw [zeroCoverTangentMixture, Measure.sum_apply _ hS]
  have hdis : Pairwise (Function.onFun Disjoint
      (fun n => S ∩ zeroCoverTangentSection n)) := by
    intro n m hnm
    exact (zeroCoverTangentSection_pairwiseDisjoint hnm).mono
      (Set.inter_subset_right) (Set.inter_subset_right)
  have hmeas : ∀ n, MeasurableSet (S ∩ zeroCoverTangentSection n) :=
    fun n => hS.inter (measurableSet_zeroCoverTangentSection n)
  have hunion : (⋃ n, S ∩ zeroCoverTangentSection n) = S := by
    ext t
    simp [← Set.inter_iUnion, zeroCoverTangentSection_iUnion_eq_univ]
  simp_rw [Measure.restrict_apply hS]
  rw [← measure_iUnion hdis hmeas, hunion]

/-- The subprobability component carried by one original zero-cover
cell's zero-normal section. -/
def zeroCoverAmbientComponent (n : ℕ) : Measure (NSRSAmbient 2) :=
  Measure.map affineSheetHorizontalParam
    ((gaussianReal 0 1).restrict (zeroCoverTangentSection n))

theorem zeroCoverAmbientComponent_univ (n : ℕ) :
    zeroCoverAmbientComponent n Set.univ =
      (gaussianReal 0 1) (zeroCoverTangentSection n) := by
  rw [zeroCoverAmbientComponent, Measure.map_apply
    affineSheetHorizontalParam_isometry.continuous.measurable MeasurableSet.univ]
  simp

theorem zeroCoverCoefficient_eq_ambientComponent_mass (n : ℕ) :
    zeroCoverCoefficient n = (zeroCoverAmbientComponent n Set.univ).toReal := by
  rw [zeroCoverAmbientComponent_univ]
  rfl

/-- Transporting the same tangent components along the actual affine zero
section yields exactly the previously proved physical limit law. -/
def zeroCoverAmbientLimitMixture : Measure (NSRSAmbient 2) :=
  Measure.map affineSheetHorizontalParam zeroCoverTangentMixture

theorem zeroCoverAmbientLimitMixture_eq_actualLaw :
    zeroCoverAmbientLimitMixture = affineActualZeroFibreGaussianLaw := by
  rw [zeroCoverAmbientLimitMixture, zeroCoverTangentMixture_eq_gaussian]
  rfl

theorem zeroCoverAmbientLimitMixture_eq_sum_components :
    zeroCoverAmbientLimitMixture = Measure.sum zeroCoverAmbientComponent := by
  unfold zeroCoverAmbientLimitMixture zeroCoverTangentMixture
  rw [Measure.map_sum
    affineSheetHorizontalParam_isometry.continuous.measurable.aemeasurable]
  rfl

/-- The genuine affine posterior converges in unit-BL sense to the
same-allocation zero-cover mixture. -/
theorem affine_actualPosterior_BL_converges_zeroCoverMixture :
    BoundedLipschitzConverges
      (fun epsilon => residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon)
      zeroCoverAmbientLimitMixture := by
  rw [zeroCoverAmbientLimitMixture_eq_actualLaw]
  exact affineActualPosterior_boundedLipschitzConverges_zeroFibreGaussian

end
end VPSP.N2AffineZeroCoverLimitMixture20260927

#print axioms VPSP.N2AffineZeroCoverLimitMixture20260927.exists_eventual_zeroCover_fullEvidence_sub_cellHead_lt
#print axioms VPSP.N2AffineZeroCoverLimitMixture20260927.zeroCoverTangentMixture_eq_gaussian
#print axioms VPSP.N2AffineZeroCoverLimitMixture20260927.affine_actualPosterior_BL_converges_zeroCoverMixture

#print axioms VPSP.N2AffineZeroCoverLimitMixture20260927.zeroCoverAmbientLimitMixture_eq_sum_components

#print axioms VPSP.N2AffineZeroCoverLimitMixture20260927.zeroCoverCoefficient_eq_ambientComponent_mass

#print axioms VPSP.N2AffineZeroCoverLimitMixture20260927.exists_eventual_zeroCover_fullEvidence_cellHead_dist_lt
