import Research.NoiseSelectedRectification.P2NSRSFiniteHeadPosteriorSuppression
import Research.NoiseSelectedRectification.P2BoundedLipschitzWeakTopology
import Research.NoiseSelectedRectification.P2NSRSActualTubeAllocation

/-! The literal finite-head decomposition for the actual NSR-S posterior. -/
namespace VPSP.P2N3LiteralPosteriorHeadTail20260926

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSFiniteHeadRankSuppression
open VPSP.P2NSRSFiniteHeadPosteriorSuppression
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P1StratifiedActualPosteriorLaw VPSP.P2NSRSActualTubeAllocation
open scoped ENNReal BigOperators

noncomputable section

theorem integral_literalPosterior_eq_head_add_complement
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (head : Finset ℕ) (test : NSRSAmbient d → ℝ)
    (htest : IsUnitBoundedLipschitz test)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ z, test z ∂residualPosteriorMeasure data μ ε) =
      (∑ n ∈ head, ∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        test z ∂residualPosteriorMeasure data μ ε) +
      ∫ z in (headRegion data hclean howner hnonescape hne head)ᶜ,
        test z ∂residualPosteriorMeasure data μ ε := by
  letI : IsProbabilityMeasure (residualPosteriorMeasure data μ ε) :=
    residualPosteriorMeasure_isProbability data hclean μ hε
  have ht : Integrable test (residualPosteriorMeasure data μ ε) :=
    Integrable.of_bound htest.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => htest.1 z)
  have hc := measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
  have hh : MeasurableSet (headRegion data hclean howner hnonescape hne head) :=
    head.measurableSet_biUnion (fun n _ => hc n)
  rw [(integral_add_compl hh ht).symm]
  congr 1
  change (∫ z in ⋃ n ∈ head,
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      test z ∂residualPosteriorMeasure data μ ε) = _
  exact integral_biUnion_finset head (fun n _ => hc n)
    (fun i _ j _ hij => pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne hij)
    (fun n _ => ht.integrableOn)

/-- The exact finite-head omitted error is controlled by the mass of the
literal complement under the actual normalized posterior. This isolates the
physical-tail comparison still needed by Route A. -/
theorem dist_literalPosterior_head_le_complement_mass
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (head : Finset ℕ) (test : NSRSAmbient d → ℝ)
    (htest : IsUnitBoundedLipschitz test)
    {ε : ℝ} (hε : 0 < ε) :
    dist (∫ z, test z ∂residualPosteriorMeasure data μ ε)
      (∑ n ∈ head, ∫ z in nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne n, test z ∂residualPosteriorMeasure data μ ε) ≤
      (residualPosteriorMeasure data μ ε
        (headRegion data hclean howner hnonescape hne head)ᶜ).toReal := by
  letI : IsProbabilityMeasure (residualPosteriorMeasure data μ ε) :=
    residualPosteriorMeasure_isProbability data hclean μ hε
  rw [integral_literalPosterior_eq_head_add_complement data hclean howner
    hnonescape hne μ head test htest hε, dist_eq_norm]
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := residualPosteriorMeasure data μ ε)
    (s := (headRegion data hclean howner hnonescape hne head)ᶜ)
    (f := test) (C := 1) (measure_lt_top _ _)
    (fun z _ => htest.1 z)
  simpa only [add_sub_cancel_left, one_mul, Measure.real_def] using h

/-- The same omitted error with the actual Gaussian likelihood numerator and
the actual full evidence in the denominator. No physical-cell measure is
substituted for the ambient posterior in this identity. -/
theorem dist_literalPosterior_head_le_normalized_complement_numerator
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (head : Finset ℕ) (test : NSRSAmbient d → ℝ)
    (htest : IsUnitBoundedLipschitz test)
    {ε : ℝ} (hε : 0 < ε) :
    dist (∫ z, test z ∂residualPosteriorMeasure data μ ε)
      (∑ n ∈ head, ∫ z in nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne n, test z ∂residualPosteriorMeasure data μ ε) ≤
      (∫ z in (headRegion data hclean howner hnonescape hne head)ᶜ,
        residualGaussianLikelihood data ε z ∂μ) /
      (∫ z, residualGaussianLikelihood data ε z ∂μ) := by
  have hc := measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
  have hh : MeasurableSet (headRegion data hclean howner hnonescape hne head) :=
    head.measurableSet_biUnion (fun n _ => hc n)
  rw [← residualPosteriorMeasure_toReal_apply data hclean μ _ hh.compl hε]
  exact dist_literalPosterior_head_le_complement_mass data hclean howner
    hnonescape hne μ head test htest hε

/-- Measure-level comparison needed to consume a certified physical tail:
each literal posterior cell outside the head is charged to the corresponding
physical image mass; the actual promoted cemetery remains separate. -/
theorem literalPosterior_head_complement_le_physical_tail_add_cemetery
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (head : Finset ℕ) (physicalMass : ℕ → ℝ≥0∞)
    (ε : ℝ)
    (hcell : ∀ n, n ∉ head →
      residualPosteriorMeasure data μ ε
        (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) ≤
          physicalMass n) :
    residualPosteriorMeasure data μ ε
      (headRegion data hclean howner hnonescape hne head)ᶜ ≤
      residualPosteriorMeasure data μ ε
        ((nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ) +
      ∑' n : {n : ℕ // n ∉ head}, physicalMass n := by
  let allocation := promotedPhysicalTubeAllocation data hclean howner hnonescape hne
  have hcover : (headRegion data hclean howner hnonescape hne head)ᶜ ⊆
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ ∪
        ⋃ n : {n : ℕ // n ∉ head},
          nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
    intro x hx
    by_cases hr : x ∈ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne
    · right
      change x ∈ ⋃ n : ℕ,
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n at hr
      rcases Set.mem_iUnion.mp hr with ⟨n, hn⟩
      have hnot : n ∉ head := by
        intro hni
        exact hx (Set.mem_biUnion hni hn)
      exact Set.mem_iUnion.mpr ⟨⟨n, hnot⟩, hn⟩
    · exact Or.inl hr
  calc
    residualPosteriorMeasure data μ ε
        (headRegion data hclean howner hnonescape hne head)ᶜ ≤
      residualPosteriorMeasure data μ ε
        ((nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ ∪
          ⋃ n : {n : ℕ // n ∉ head},
            nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) :=
      measure_mono hcover
    _ ≤ residualPosteriorMeasure data μ ε
          ((nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ) +
        residualPosteriorMeasure data μ ε
          (⋃ n : {n : ℕ // n ∉ head},
            nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) :=
      measure_union_le _ _
    _ ≤ residualPosteriorMeasure data μ ε
          ((nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ) +
        ∑' n : {n : ℕ // n ∉ head},
          residualPosteriorMeasure data μ ε
            (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) := by
      exact add_le_add_right
        (measure_iUnion_le (μ := residualPosteriorMeasure data μ ε)
          (fun n : {n : ℕ // n ∉ head} =>
            nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)) _
    _ ≤ _ := by
      exact add_le_add_right (ENNReal.tsum_le_tsum
        (fun n : {n : ℕ // n ∉ head} => hcell n n.property)) _

end
end VPSP.P2N3LiteralPosteriorHeadTail20260926

#print axioms VPSP.P2N3LiteralPosteriorHeadTail20260926.integral_literalPosterior_eq_head_add_complement
#print axioms VPSP.P2N3LiteralPosteriorHeadTail20260926.dist_literalPosterior_head_le_complement_mass
#print axioms VPSP.P2N3LiteralPosteriorHeadTail20260926.dist_literalPosterior_head_le_normalized_complement_numerator
#print axioms VPSP.P2N3LiteralPosteriorHeadTail20260926.literalPosterior_head_complement_le_physical_tail_add_cemetery
