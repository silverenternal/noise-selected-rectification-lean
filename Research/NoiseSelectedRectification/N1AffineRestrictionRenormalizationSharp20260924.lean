import Research.NoiseSelectedRectification.N1AffineFixedCandidateRestrictionError20260924

/-!
# Sharp event error for restriction and renormalization

For a probability measure and a positive measurable event `U`, restriction
to `U` followed by renormalization has eventwise error at most `μ.real Uᶜ`.
The bound is sharp: the measurable event `Uᶜ` attains it exactly.

The final theorems instantiate this certificate for the epsilon-independent
`affineUniformCandidateUnion` and the genuine affine residual posterior.
-/

namespace VPSP.N1AffineRestrictionRenormalizationSharp20260924

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineUniformGlobalOwnedCOV20260924
open VPSP.N1AffinePosteriorCandidateRestrictionError20260924
open VPSP.N1AffineFixedCandidatePosteriorComplement20260924
open VPSP.N1AffineFixedCandidateRestrictionError20260924
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The complement of the retained event attains the constant-one error
bound for restriction followed by renormalization. -/
theorem abs_measureReal_compl_sub_affineNormalize_restrict_eq_compl
    {X : Type*} [MeasurableSpace X]
    (law : Measure X) [IsProbabilityMeasure law]
    {U : Set X} (hU : MeasurableSet U) (hUpos : 0 < law.real U) :
    |law.real Uᶜ -
        (affineNormalizeMeasure (law.restrict U)).real Uᶜ| =
      law.real Uᶜ := by
  rw [affineNormalize_restrict_measureReal_apply law hU hU.compl hUpos]
  simp only [compl_inter_self, measureReal_empty, zero_div, sub_zero,
    abs_of_nonneg measureReal_nonneg]

/-- Operational exact-supremum certificate: every measurable-event error is
bounded by `law.real Uᶜ`, and the measurable event `Uᶜ` attains that value. -/
theorem restriction_renormalization_event_error_sharp
    {X : Type*} [MeasurableSpace X]
    (law : Measure X) [IsProbabilityMeasure law]
    {U : Set X} (hU : MeasurableSet U) (hUpos : 0 < law.real U) :
    (∀ S : Set X, MeasurableSet S →
      |law.real S - (affineNormalizeMeasure (law.restrict U)).real S| ≤
        law.real Uᶜ) ∧
    MeasurableSet Uᶜ ∧
    |law.real Uᶜ -
        (affineNormalizeMeasure (law.restrict U)).real Uᶜ| =
      law.real Uᶜ := by
  refine ⟨?_, hU.compl, ?_⟩
  · intro S hS
    exact abs_measureReal_sub_affineNormalize_restrict_le_compl
      law hU hS hUpos
  · exact abs_measureReal_compl_sub_affineNormalize_restrict_eq_compl
      law hU hUpos

/-- For the genuine affine posterior, whenever the fixed candidate complement
has mass below one, its complement exactly attains the restriction and
renormalization error bound. -/
theorem actualResidualPosterior_fixedCandidate_eventError_sharp
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hcompl : (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon).real
        (affineUniformCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne))ᶜ < 1) :
    let law := residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon
    let U : Set Plane := affineUniformCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne)
    (∀ S : Set Plane, MeasurableSet S →
      |law.real S - (affineNormalizeMeasure (law.restrict U)).real S| ≤
        law.real Uᶜ) ∧
    MeasurableSet Uᶜ ∧
    |law.real Uᶜ - (affineNormalizeMeasure (law.restrict U)).real Uᶜ| =
      law.real Uᶜ := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  dsimp only
  letI : IsProbabilityMeasure
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  apply restriction_renormalization_event_error_sharp
  · exact (isOpen_affineUniformCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne)).measurableSet
  · exact actualResidualPosterior_fixedCandidate_pos_of_compl_lt_one
      (A := A) (hnonescape := hnonescape) (hne := hne) hepsilon hcompl

/-- The sharp fixed-candidate certificate holds eventually along positive
noise tending to zero. -/
theorem eventually_actualResidualPosterior_fixedCandidate_eventError_sharp
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      let law := residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
      let U : Set Plane := affineUniformCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne)
      (∀ S : Set Plane, MeasurableSet S →
        |law.real S - (affineNormalizeMeasure (law.restrict U)).real S| ≤
          law.real Uᶜ) ∧
      MeasurableSet Uᶜ ∧
      |law.real Uᶜ - (affineNormalizeMeasure (law.restrict U)).real Uᶜ| =
        law.real Uᶜ := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  let U : Set Plane := affineUniformCandidateUnion
    (A := A) (hnonescape := hnonescape) (hne := hne)
  have hcompl :=
    tendsto_actualResidualPosterior_fixedCandidate_compl_toReal_zero
      (A := A) (hnonescape := hnonescape) (hne := hne)
  have hcompl_lt_one : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon).real Uᶜ < 1 :=
    (tendsto_order.1 hcompl).2 1 zero_lt_one
  filter_upwards [hcompl_lt_one, self_mem_nhdsWithin] with epsilon hlt hepsilon
  exact actualResidualPosterior_fixedCandidate_eventError_sharp
    (A := A) (hnonescape := hnonescape) (hne := hne) hepsilon (by simpa [U] using hlt)

end
end VPSP.N1AffineRestrictionRenormalizationSharp20260924

#print axioms VPSP.N1AffineRestrictionRenormalizationSharp20260924.abs_measureReal_compl_sub_affineNormalize_restrict_eq_compl
#print axioms VPSP.N1AffineRestrictionRenormalizationSharp20260924.restriction_renormalization_event_error_sharp
#print axioms VPSP.N1AffineRestrictionRenormalizationSharp20260924.actualResidualPosterior_fixedCandidate_eventError_sharp
#print axioms VPSP.N1AffineRestrictionRenormalizationSharp20260924.eventually_actualResidualPosterior_fixedCandidate_eventError_sharp
