import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedTubePhysicalCOV20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalIsolatedFullSourceLikelihood20260927
import Research.NoiseSelectedRectification.N2PeriodicPerturbedPhysicalEvidence20260927
import Research.NoiseSelectedRectification.N3PeriodicOriginalSelectedIsolatedRootScaleDCT20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927

/-! The original selected isolated-label subunion outside all explicit
isolated boxes has a fixed residual gap. The boxes are used only to partition
the same physical subunion; no atlas owner is substituted. -/

namespace VPSP.N3PeriodicOriginalSelectedIsolatedOffTubeRemainder20260927

open Filter Set MeasureTheory ProbabilityTheory Topology
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalIsolatedFullSourceLikelihood20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedTubePhysicalCOV20260927
open VPSP.N2PeriodicPerturbedPhysicalEvidence20260927
open VPSP.N3PeriodicOriginalSelectedIsolatedRootScaleDCT20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927

noncomputable section

def originalIsolatedTubePlaneUnion : Set Plane :=
  ⋃ k : ℤ, planeToPair ⁻¹' periodicIsolatedTube k

def originalSelectedIsolatedOffTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set Plane :=
  originalSelectedIsolatedLabelUnion hnonescape hne \ originalIsolatedTubePlaneUnion

theorem measurableSet_originalIsolatedTubePlaneUnion :
    MeasurableSet originalIsolatedTubePlaneUnion := by
  unfold originalIsolatedTubePlaneUnion
  exact MeasurableSet.iUnion fun k =>
    (measurableSet_periodicIsolatedTube k).preimage continuous_planeToPair.measurable

theorem measurableSet_originalSelectedIsolatedOffTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (originalSelectedIsolatedOffTube hnonescape hne) :=
  (measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne).diff
    measurableSet_originalIsolatedTubePlaneUnion

theorem root_quarterBall_subset_isolatedTube (k : ℤ) :
    Metric.ball (pairToPlane (periodicIsolatedPoint k)) (1 / 4 : ℝ) ⊆
      planeToPair ⁻¹' periodicIsolatedTube k := by
  intro z hz
  have hnorm : ‖z - pairToPlane (periodicIsolatedPoint k)‖ < 1 / 4 := by
    simpa [dist_eq_norm] using hz
  have hfirst := abs_planeToPair_fst_le_norm
    (z - pairToPlane (periodicIsolatedPoint k))
  have hsecond := abs_planeToPair_snd_le_norm
    (z - pairToPlane (periodicIsolatedPoint k))
  have hfst : |(planeToPair z).1 - (k : ℝ)| < 1 / 4 := by
    have heq : (planeToPair (z - pairToPlane (periodicIsolatedPoint k))).1 =
        (planeToPair z).1 - (k : ℝ) := by
      rw [← planeToPairLinear_apply, map_sub,
        planeToPairLinear_apply, planeToPairLinear_apply,
        planeToPair_pairToPlane]
      rfl
    exact (heq ▸ hfirst).trans_lt hnorm
  have hsnd : |(planeToPair z).2 - 1| < 1 / 4 := by
    have heq : (planeToPair (z - pairToPlane (periodicIsolatedPoint k))).2 =
        (planeToPair z).2 - 1 := by
      rw [← planeToPairLinear_apply, map_sub,
        planeToPairLinear_apply, planeToPairLinear_apply,
        planeToPair_pairToPlane]
      rfl
    exact (heq ▸ hsecond).trans_lt hnorm
  change (planeToPair z).1 ∈ Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 1 / 4) ∧
    (planeToPair z).2 ∈ Ioo (1 / 2 : ℝ) (3 / 2)
  constructor <;> constructor <;> linarith [abs_lt.mp hfst, abs_lt.mp hsnd]

theorem originalSelectedIsolatedOffTube_residual_gap
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {z : Plane} (hz : z ∈ originalSelectedIsolatedOffTube hnonescape hne) :
    (1 / 12 : ℝ) ≤ ‖periodicNSRSSkeleton.residual z‖ := by
  have hsource : z ∈ originalIsolatedGridFullSource :=
    originalSelectedIsolatedLabelUnion_subset_fullSource hnonescape hne hz.1
  obtain ⟨k, hdist⟩ := originalIsolatedGridFullSource_error_bound hsource
  apply le_of_not_gt
  intro hsmall
  have hquarter : z ∈ Metric.ball (pairToPlane (periodicIsolatedPoint k))
      (1 / 4 : ℝ) := by
    change dist z (pairToPlane (periodicIsolatedPoint k)) < 1 / 4
    linarith
  have htube := root_quarterBall_subset_isolatedTube k hquarter
  exact hz.2 (Set.mem_iUnion.mpr ⟨k, htube⟩)

theorem originalSelectedIsolatedOffTube_likelihood_le_exponential
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in originalSelectedIsolatedOffTube hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      Real.exp (-((1 / 12 : ℝ) ^ 2 / (2 * epsilon ^ 2))) := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  let R := originalSelectedIsolatedOffTube hnonescape hne
  let C := Real.exp (-((1 / 12 : ℝ) ^ 2 / (2 * epsilon ^ 2)))
  have hf : Integrable (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
      periodicStandardGaussianPrior := by
    have hm : AEStronglyMeasurable
        (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
        periodicStandardGaussianPrior :=
      (continuous_residualGaussianLikelihood periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility epsilon).aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hm ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (residualGaussianLikelihood_nonneg_le_one
          periodicNSRSSkeleton hepsilon z).1]
      exact (residualGaussianLikelihood_nonneg_le_one
        periodicNSRSSkeleton hepsilon z).2
  have hpoint : ∀ z ∈ R,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ≤ C := by
    intro z hz
    have hgap := originalSelectedIsolatedOffTube_residual_gap hnonescape hne hz
    have hsq : (1 / 12 : ℝ) ^ 2 ≤ ‖periodicNSRSSkeleton.residual z‖ ^ 2 :=
      (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hgap
    have hden : 0 < 2 * epsilon ^ 2 := by positivity
    have hquot : (1 / 12 : ℝ) ^ 2 / (2 * epsilon ^ 2) ≤
        ‖periodicNSRSSkeleton.residual z‖ ^ 2 / (2 * epsilon ^ 2) :=
      (div_le_div_iff_of_pos_right hden).2 hsq
    unfold residualGaussianLikelihood C
    rw [neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hquot)
  have hfirst : (∫ z in R,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤ ∫ z in R, C ∂periodicStandardGaussianPrior := by
    apply setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn
      (measurableSet_originalSelectedIsolatedOffTube hnonescape hne)
    exact hpoint
  have hsecond : (∫ z in R, C ∂periodicStandardGaussianPrior) ≤
      ∫ z : Plane, C ∂periodicStandardGaussianPrior := by
    simp only [integral_const, Measure.restrict_apply_univ, Measure.real,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (measureReal_mono (Set.subset_univ R)) (Real.exp_pos _).le
  have hconst : (∫ z : Plane, C ∂periodicStandardGaussianPrior) = C := by
    simp
  exact hfirst.trans (hsecond.trans_eq hconst)

def originalSelectedIsolatedOffTubeLikelihood
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  ∫ z in originalSelectedIsolatedOffTube hnonescape hne,
    residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
      periodicStandardGaussianPrior

theorem originalSelectedIsolatedOffTubeLikelihood_secondOrder_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      originalSelectedIsolatedOffTubeLikelihood hnonescape hne epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htail := tendsto_inv_sq_mul_exp_neg_inv_sq
    (a := ((1 / 12 : ℝ) ^ 2 / 2)) (by norm_num)
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (epsilon ^ 2)⁻¹ *
        originalSelectedIsolatedOffTubeLikelihood hnonescape hne epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg epsilon))
      (integral_nonneg fun z =>
        (residualGaussianLikelihood_nonneg_le_one
          periodicNSRSSkeleton hepsilon z).1)
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (epsilon ^ 2)⁻¹ *
        originalSelectedIsolatedOffTubeLikelihood hnonescape hne epsilon ≤
      (epsilon ^ 2)⁻¹ * Real.exp
        (-((1 / 12 : ℝ) ^ 2 / 2) / epsilon ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hb := originalSelectedIsolatedOffTube_likelihood_le_exponential
      hnonescape hne hepsilon
    have hmul := mul_le_mul_of_nonneg_left hb
      (inv_nonneg.mpr (sq_nonneg epsilon))
    convert hmul using 1 <;> try rfl
    congr 2
    ring
  exact squeeze_zero' hnonneg hupper htail

theorem originalSelectedIsolatedLabelUnion_eq_tubeSlices_union_offTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    originalSelectedIsolatedLabelUnion hnonescape hne =
      (⋃ k : ℤ, originalSelectedIsolatedTubePlaneSlice hnonescape hne k) ∪
        originalSelectedIsolatedOffTube hnonescape hne := by
  ext z
  constructor
  · intro hz
    by_cases htube : z ∈ originalIsolatedTubePlaneUnion
    · left
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp htube
      exact Set.mem_iUnion.mpr ⟨k, ⟨hz, hk⟩⟩
    · exact Or.inr ⟨hz, htube⟩
  · rintro (hz | hz)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
      exact hk.1
    · exact hz.1

theorem pairwise_disjoint_originalSelectedIsolatedTubePlaneSlice
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (originalSelectedIsolatedTubePlaneSlice hnonescape hne)) := by
  intro k l hkl
  change Disjoint (originalSelectedIsolatedTubePlaneSlice hnonescape hne k)
    (originalSelectedIsolatedTubePlaneSlice hnonescape hne l)
  rw [Set.disjoint_left]
  intro z hzk hzl
  exact Set.disjoint_left.mp (periodicIsolatedTube_disjoint hkl)
    hzk.2 hzl.2

theorem originalSelectedIsolatedTubeSlices_disjoint_offTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Disjoint (⋃ k : ℤ, originalSelectedIsolatedTubePlaneSlice hnonescape hne k)
      (originalSelectedIsolatedOffTube hnonescape hne) := by
  rw [Set.disjoint_left]
  intro z hz hoff
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
  exact hoff.2 (Set.mem_iUnion.mpr ⟨k, hk.2⟩)

theorem originalSelectedIsolated_likelihood_eq_tsum_tubeSlices_add_offTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) =
      (∑' k : ℤ, ∫ z in originalSelectedIsolatedTubePlaneSlice hnonescape hne k,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) +
      originalSelectedIsolatedOffTubeLikelihood hnonescape hne epsilon := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
      periodicStandardGaussianPrior := by
    have hm : AEStronglyMeasurable
        (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
        periodicStandardGaussianPrior :=
      (continuous_residualGaussianLikelihood periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility epsilon).aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hm ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (residualGaussianLikelihood_nonneg_le_one
          periodicNSRSSkeleton hepsilon z).1]
      exact (residualGaussianLikelihood_nonneg_le_one
        periodicNSRSSkeleton hepsilon z).2
  have hR : ∀ k : ℤ,
      MeasurableSet (originalSelectedIsolatedTubePlaneSlice hnonescape hne k) :=
    measurableSet_originalSelectedIsolatedTubePlaneSlice hnonescape hne
  have hU : MeasurableSet
      (⋃ k : ℤ, originalSelectedIsolatedTubePlaneSlice hnonescape hne k) :=
    MeasurableSet.iUnion hR
  rw [originalSelectedIsolatedLabelUnion_eq_tubeSlices_union_offTube
    hnonescape hne]
  have hsplit := setIntegral_union
    (originalSelectedIsolatedTubeSlices_disjoint_offTube hnonescape hne)
    (measurableSet_originalSelectedIsolatedOffTube hnonescape hne)
    hf.integrableOn hf.integrableOn
  rw [hsplit]
  rw [integral_iUnion hR
    (pairwise_disjoint_originalSelectedIsolatedTubePlaneSlice hnonescape hne)
    hf.integrableOn]
  rfl

theorem originalSelectedIsolated_likelihood_eq_scaledTsum_add_offTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) =
      epsilon ^ 2 * (∑' i : ℕ,
        originalSelectedRootScaledMass hnonescape hne epsilon i) +
      originalSelectedIsolatedOffTubeLikelihood hnonescape hne epsilon := by
  rw [originalSelectedIsolated_likelihood_eq_tsum_tubeSlices_add_offTube
    hnonescape hne hepsilon]
  let f : ℤ → ℝ := fun k =>
    ∫ z in originalSelectedIsolatedTubePlaneSlice hnonescape hne k,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior
  have hindex : (∑' k : ℤ, f k) =
      ∑' i : ℕ, f (periodicIsolatedIndex i) := by
    simpa only [periodicIsolatedIndex] using
      (Equiv.tsum_eq (Equiv.intEquivNat.symm) f).symm
  rw [show (∑' k : ℤ, ∫ z in originalSelectedIsolatedTubePlaneSlice hnonescape hne k,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) = ∑' k : ℤ, f k from rfl, hindex]
  have hscaled : Summable (originalSelectedRootScaledMass hnonescape hne epsilon) :=
    summable_isolatedAggregateMajorant.of_nonneg_of_le
      (originalSelectedRootScaledMass_nonneg hnonescape hne epsilon)
      (originalSelectedRootScaledMass_le_majorant hnonescape hne hepsilon.ne')
  rw [← hscaled.tsum_mul_left (epsilon ^ 2)]
  congr 1
  apply tsum_congr
  intro i
  dsimp only [f, originalSelectedRootScaledMass]
  rw [originalSelectedIsolatedTube_likelihood_eq_scaledDensity
    hnonescape hne (periodicIsolatedIndex i) hepsilon]
  ring

theorem originalSelectedIsolatedLabelUnion_secondOrder_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      ∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior)
      (𝓝[>] (0 : ℝ))
      (𝓝 VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927.isolatedSecondOrderTotalCoefficient) := by
  have hmain := originalSelectedRootScaledMass_tsum_tendsto hnonescape hne
  have hoff := originalSelectedIsolatedOffTubeLikelihood_secondOrder_zero
    hnonescape hne
  have hlimit := hmain.add hoff
  have heq : (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      ∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => (∑' i : ℕ,
        originalSelectedRootScaledMass hnonescape hne epsilon i) +
        (epsilon ^ 2)⁻¹ * originalSelectedIsolatedOffTubeLikelihood
          hnonescape hne epsilon) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [originalSelectedIsolated_likelihood_eq_scaledTsum_add_offTube
      hnonescape hne hpos]
    field_simp [hpos.ne']
  simpa only [add_zero] using hlimit.congr' heq.symm

/-- The true full-posterior rare-event mass of the literal original selected
isolated-label subunion has the corresponding first-order coefficient. -/
theorem originalSelectedIsolatedPosteriorMass_div_epsilon_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      originalSelectedIsolatedPosteriorMass hnonescape hne epsilon / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (isolatedSecondOrderTotalCoefficient /
        explicitFirstOrderEvidenceCoefficient)) := by
  have hratio :=
    (originalSelectedIsolatedLabelUnion_secondOrder_tendsto hnonescape hne).div
      explicitFullGaussianEvidence_firstOrder_tendsto
      (ne_of_gt explicitFirstOrderEvidenceCoefficient_pos)
  have heq : (fun epsilon : ℝ =>
      originalSelectedIsolatedPosteriorMass hnonescape hne epsilon / epsilon) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun epsilon => ((epsilon ^ 2)⁻¹ *
        ∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior) /
        (epsilon⁻¹ * explicitFullGaussianEvidence epsilon)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [originalSelectedIsolatedPosteriorMass_eq_fullEvidenceRatio
      hnonescape hne hpos]
    field_simp [hpos.ne', (explicitFullGaussianEvidence_pos epsilon).ne']
  exact hratio.congr' heq.symm

#print axioms originalSelectedIsolatedOffTube_residual_gap
#print axioms originalSelectedIsolatedOffTube_likelihood_le_exponential
#print axioms originalSelectedIsolatedOffTubeLikelihood_secondOrder_zero
#print axioms originalSelectedIsolated_likelihood_eq_tsum_tubeSlices_add_offTube
#print axioms originalSelectedIsolatedLabelUnion_secondOrder_tendsto
#print axioms originalSelectedIsolatedPosteriorMass_div_epsilon_tendsto

end
end VPSP.N3PeriodicOriginalSelectedIsolatedOffTubeRemainder20260927
