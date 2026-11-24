import Research.NoiseSelectedRectification.N1AffineFullPosteriorCandidateUnionMiddleware20260924
import Mathlib.MeasureTheory.Measure.Real

/-!
# Event error for restriction followed by renormalization

For a probability law and a positive measurable event, conditioning by
restriction and algebraic renormalization changes the probability of every
measurable event by at most the mass of the omitted complement.  The second
half of the file instantiates this exact eventwise total-variation bound for
the affine physical posterior and its refined owned source.
-/

namespace VPSP.N1AffinePosteriorCandidateRestrictionError20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924
open VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Evaluation formula for the project's algebraic normalization of a
measurable restriction. -/
theorem affineNormalize_restrict_measureReal_apply
    {X : Type*} [MeasurableSpace X]
    (law : Measure X) [IsFiniteMeasure law]
    {A S : Set X} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hApos : 0 < law.real A) :
    (affineNormalizeMeasure (law.restrict A)).real S =
      law.real (S ∩ A) / law.real A := by
  rw [affineNormalizeMeasure, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply hS, Measure.restrict_apply_univ,
    ENNReal.toReal_inv]
  rw [inv_mul_eq_div]
  rfl

/-- Eventwise total-variation bound for conditioning on `A`.  The sole error
is the original probability of `Aᶜ`; the constant is exactly one. -/
theorem abs_measureReal_sub_affineNormalize_restrict_le_compl
    {X : Type*} [MeasurableSpace X]
    (law : Measure X) [IsProbabilityMeasure law]
    {A S : Set X} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hApos : 0 < law.real A) :
    |law.real S - (affineNormalizeMeasure (law.restrict A)).real S| ≤
      law.real Aᶜ := by
  rw [affineNormalize_restrict_measureReal_apply law hA hS hApos]
  let p := law.real (S ∩ A)
  let q := law.real (S ∩ Aᶜ)
  let h := law.real A
  let t := law.real Aᶜ
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hh0 : 0 ≤ h := measureReal_nonneg
  have ht0 : 0 ≤ t := measureReal_nonneg
  have hp_le : p ≤ h := by
    exact measureReal_mono inter_subset_right
  have hq_le : q ≤ t := by
    exact measureReal_mono inter_subset_right
  have hht : h + t = 1 := by
    exact probReal_add_probReal_compl hA
  have hSsplit : law.real S = p + q := by
    have hs := measureReal_inter_add_sdiff (μ := law) (s := S) hA
    simpa [p, q, sdiff_eq, inter_comm] using hs.symm
  have hhpos : 0 < h := hApos
  have hratio0 : 0 ≤ p / h := div_nonneg hp0 hh0
  have hratio_le : p / h ≤ 1 := (div_le_one hhpos).2 hp_le
  have hrewrite : law.real S - p / h = q - t * (p / h) := by
    rw [hSsplit]
    field_simp
    nlinarith
  rw [hrewrite]
  apply abs_le.2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hratio_le ht0]
  · nlinarith [mul_nonneg ht0 hratio0]

/-- The refined candidate union has positive genuine-posterior mass.  This is
extracted from the already proved probability normalization of the restricted
complete numerator, then transported through the exact full-posterior
identification. -/
theorem residualPosteriorMeasure_candidateUnion_pos
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < (residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon).real
      (affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) := by
  let U := affineC1LivePhysicalCandidateUnion
    (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon
  let μ := affineCompletePhysicalNumeratorMeasure prior epsilon
  have hprob :=
    (affineC1Live_restrictedPhysicalNumerator_probability_COV
      A hnonescape hne prior hepsilon (fun z => ⟨(0, 0), (0, 0)⟩)
      measurable_const).1
  have hraw : 0 < (μ.restrict U) Set.univ := by
    by_contra hnot
    have hzero : (μ.restrict U) Set.univ = 0 := not_lt.mp hnot |> nonpos_iff_eq_zero.mp
    have huniv := hprob.measure_univ
    rw [affineNormalizeMeasure, Measure.smul_apply, hzero] at huniv
    simp at huniv
  have hfull : 0 < μ Set.univ :=
    lt_of_lt_of_le hraw ((Measure.restrict_le_self (μ := μ) (s := U)) Set.univ)
  have hfullFinite : μ Set.univ ≠ ∞ := by
    change affineCompletePhysicalNumeratorMeasure prior epsilon Set.univ ≠ ∞
    rw [← affineActualPhysicalNumeratorMeasure_eq_complete prior epsilon,
      affineActualPhysicalNumeratorMeasure_univ priorMeasure hepsilon]
    exact ENNReal.ofReal_ne_top
  have hU : 0 < μ U := by
    simpa [Measure.restrict_apply_univ] using hraw
  rw [residualPosteriorMeasure_eq_affineNormalize_completeNumerator prior hepsilon,
    affineNormalizeMeasure, measureReal_ennreal_smul_apply]
  change 0 < (μ Set.univ)⁻¹.toReal * μ.real U
  exact mul_pos
    (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hfullFinite)
      (ENNReal.inv_ne_top.mpr hfull.ne'))
    (ENNReal.toReal_pos hU.ne' (measure_ne_top_of_subset (Set.subset_univ U) hfullFinite))

/-- Literal N1 instance: every measurable event differs between the genuine
physical posterior and the candidate-restricted, renormalized law by at most
the genuine posterior mass omitted by the same candidate union. -/
theorem residualPosterior_event_error_le_candidateUnion_compl
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {S : Set Plane} (hS : MeasurableSet S) :
    |(residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon).real S -
        (affineNormalizeMeasure
          ((residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon).restrict
            (affineC1LivePhysicalCandidateUnion
              (A := A) (hnonescape := hnonescape) (hne := hne)
              prior hepsilon))).real S| ≤
      (residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon).real
        (affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne)
          prior hepsilon)ᶜ := by
  letI : IsProbabilityMeasure
      (residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility priorMeasure hepsilon
  exact abs_measureReal_sub_affineNormalize_restrict_le_compl
    _ (measurableSet_affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)
    hS (residualPosteriorMeasure_candidateUnion_pos
      A hnonescape hne prior hepsilon)

end
end VPSP.N1AffinePosteriorCandidateRestrictionError20260924

#print axioms VPSP.N1AffinePosteriorCandidateRestrictionError20260924.affineNormalize_restrict_measureReal_apply
#print axioms VPSP.N1AffinePosteriorCandidateRestrictionError20260924.abs_measureReal_sub_affineNormalize_restrict_le_compl
#print axioms VPSP.N1AffinePosteriorCandidateRestrictionError20260924.residualPosteriorMeasure_candidateUnion_pos
#print axioms VPSP.N1AffinePosteriorCandidateRestrictionError20260924.residualPosterior_event_error_le_candidateUnion_compl
