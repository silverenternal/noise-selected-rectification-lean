import Research.NoiseSelectedRectification.P2N3LiteralCellCOVGapComposition20260926

/-!
# One Gaussian bound for all omitted within-cell chart gaps

Countably many individual exponential remainder bounds cannot be summed with
the same constant. The union of the literal within-cell omissions receives
one probability-prior Gaussian bound when a common residual-energy barrier
holds on that union. No chart coverage or barrier is inferred here.
-/

namespace VPSP.N3CountableWithinCellGapAggregation20260926

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P1EnergyGapPosteriorTail

noncomputable section

def omittedWithinCellChartGaps
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (image : ℕ → Set (NSRSAmbient d)) (head : Finset ℕ) :
    Set (NSRSAmbient d) :=
  ⋃ n, if n ∈ head then ∅ else
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n \ image n

theorem measurableSet_omittedWithinCellChartGaps
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (image : ℕ → Set (NSRSAmbient d))
    (himage : ∀ n, MeasurableSet (image n)) (head : Finset ℕ) :
    MeasurableSet
      (omittedWithinCellChartGaps data hclean howner hnonescape hne image head) := by
  unfold omittedWithinCellChartGaps
  apply MeasurableSet.iUnion
  intro n
  split_ifs
  · exact MeasurableSet.empty
  · exact (measurableSet_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n).diff (himage n)

/-- Countable omitted cells pay one Gaussian remainder, not one copy per
cell. The energy hypothesis is on the exact within-cell omitted set. -/
theorem omittedWithinCellChartGaps_likelihood_le_one_exponential
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (image : ℕ → Set (NSRSAmbient d))
    (himage : ∀ n, MeasurableSet (image n)) (head : Finset ℕ)
    (delta : ℝ)
    (hgap : ∀ n, n ∉ head →
      ∀ z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n \
        image n, delta ≤ residualEnergy data z)
    (ε : ℝ) (hε : 0 < ε) :
    (∫ z in omittedWithinCellChartGaps data hclean howner hnonescape hne image head,
      residualGaussianLikelihood data ε z ∂μ) ≤
      Real.exp (-delta / (2 * ε ^ 2)) := by
  have hmeas := measurableSet_omittedWithinCellChartGaps
    data hclean howner hnonescape hne image himage head
  have hgap_union : ∀ z ∈ omittedWithinCellChartGaps data hclean howner
      hnonescape hne image head, delta ≤ residualEnergy data z := by
    intro z hz
    unfold omittedWithinCellChartGaps at hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    by_cases hhead : n ∈ head
    · simp [hhead] at hn
    · simpa [hhead] using hgap n hhead z (by simpa [hhead] using hn)
  rw [residualGaussianLikelihood_eq_energyGapLikelihood]
  exact setIntegral_energyGapLikelihood_le_gapExponential μ
    (measurable_residualEnergy data hclean) (residualEnergy_nonneg data)
    hε _ hmeas hgap_union

end
end VPSP.N3CountableWithinCellGapAggregation20260926

#print axioms VPSP.N3CountableWithinCellGapAggregation20260926.omittedWithinCellChartGaps_likelihood_le_one_exponential
