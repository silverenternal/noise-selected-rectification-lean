import Research.NoiseSelectedRectification.N3PeriodicOriginalSelectedIsolatedOffTubeRemainder20260927

/-! Root-label law conditioned on the literal original canonical selected
isolated event. The tube slices are the original selected event intersected
with the explicit isolated boxes. Its off-tube remainder is retained in the
denominator and vanishes at second order. The alternative atlas is not used. -/
namespace VPSP.N3PeriodicOriginalSelectedRootLabelL1_20260927

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.P1TwoNormalGaussianMass
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927
open VPSP.N3PeriodicOriginalSelectedIsolatedRootScaleDCT20260927
open VPSP.N3PeriodicOriginalSelectedIsolatedOffTubeRemainder20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedTubePhysicalCOV20260927

noncomputable section

def originalSelectedIsolatedScaledTotal
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  (epsilon ^ 2)⁻¹ *
    ∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior

/-- A root's share of the full literal original selected isolated event.
The denominator includes its off-tube remainder. -/
def originalSelectedRootConditionalWeight
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) (i : ℕ) : ℝ :=
  (∫ z in originalSelectedIsolatedTubePlaneSlice hnonescape hne
      (periodicIsolatedIndex i),
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) /
    (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior)

/-- The same root-label conditional weight defined directly through the
actual full-evidence-normalized Bayesian posterior measure. -/
def originalSelectedRootConditionalPosteriorWeight
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) (i : ℕ) : ℝ :=
  (explicitGaussianPosterior epsilon
    (originalSelectedIsolatedTubePlaneSlice hnonescape hne
      (periodicIsolatedIndex i))).toReal /
    (explicitGaussianPosterior epsilon
      (originalSelectedIsolatedLabelUnion hnonescape hne)).toReal

theorem originalSelectedRootConditionalPosteriorWeight_eq_likelihoodRatio
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i : ℕ) :
    originalSelectedRootConditionalPosteriorWeight hnonescape hne epsilon i =
      originalSelectedRootConditionalWeight hnonescape hne epsilon i := by
  unfold originalSelectedRootConditionalPosteriorWeight
    originalSelectedRootConditionalWeight
  rw [explicitGaussianPosterior_eventMass_eq_ratio hepsilon _
      (measurableSet_originalSelectedIsolatedTubePlaneSlice hnonescape hne _),
    explicitGaussianPosterior_eventMass_eq_ratio hepsilon _
      (measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne)]
  exact div_div_div_cancel_right₀
    (explicitFullGaussianEvidence_pos epsilon).ne' _ _

private theorem normalized_by_external_total_l1
    {ι : Type*} [Countable ι] (x : ℝ → ι → ℝ) (a M : ι → ℝ)
    (D : ℝ → ℝ) (hM : Summable M) (ha : Summable a)
    (ha0 : ∀ i, 0 ≤ a i) (hA : 0 < ∑' i, a i)
    (hpoint : ∀ i, Tendsto (fun ε : ℝ => x ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 (a i)))
    (hdom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      0 ≤ x ε i ∧ x ε i ≤ M i)
    (hD : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 (∑' i, a i))) :
    Tendsto (fun ε : ℝ => ∑' i : ι,
      |x ε i / D ε - a i / (∑' j, a j)|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let A := ∑' i : ι, a i
  have hhalf : 0 < A / 2 := by dsimp [A]; linarith
  have hDlower : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), A / 2 < D ε := by
    have hAL : A / 2 < A := by dsimp [A]; linarith [hA]
    exact hD.eventually (isOpen_Ioi.mem_nhds hAL)
  let B : ι → ℝ := fun i => 2 * M i / A + a i / A
  have hB : Summable B := by
    dsimp [B]
    exact ((hM.mul_left (2 / A)).congr (by intro i; ring)).add (ha.mul_right A⁻¹)
  have hpointError (i : ι) : Tendsto (fun ε : ℝ =>
      |x ε i / D ε - a i / A|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hq := (hpoint i).div hD (ne_of_gt hA)
    have hs : Tendsto (fun ε : ℝ => x ε i / D ε - a i / A)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [A] using hq.sub_const (a i / A)
    have habs := (continuous_abs.continuousAt.tendsto (x := (0 : ℝ))).comp hs
    simpa [Function.comp_def] using habs
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖|x ε i / D ε - a i / A|‖ ≤ B i := by
    filter_upwards [hDlower, hdom] with ε hden hx
    intro i
    have hdenpos : 0 < D ε := lt_trans hhalf hden
    have hxpos : 0 ≤ x ε i := (hx i).1
    have hmpos : 0 ≤ M i := hxpos.trans (hx i).2
    have hap : 0 ≤ a i / A := div_nonneg (ha0 i) hA.le
    have hxp : 0 ≤ x ε i / D ε := div_nonneg hxpos hdenpos.le
    have hfirst : x ε i / D ε ≤ 2 * M i / A := by
      have h1 := div_le_div_of_nonneg_right (hx i).2 hdenpos.le
      have h2 : M i / D ε ≤ M i / (A / 2) :=
        div_le_div_of_nonneg_left hmpos hhalf hden.le
      calc
        x ε i / D ε ≤ M i / D ε := h1
        _ ≤ M i / (A / 2) := h2
        _ = 2 * M i / A := by field_simp [ne_of_gt hA]
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have htri : |x ε i / D ε - a i / A| ≤
        |x ε i / D ε| + |a i / A| := by
      simpa [sub_eq_add_neg] using abs_add_le (x ε i / D ε) (-(a i / A))
    rw [abs_of_nonneg hxp, abs_of_nonneg hap] at htri
    exact htri.trans (by dsimp [B]; linarith [hfirst])
  simpa [A, B] using tendsto_tsum_of_dominated_convergence hB hpointError hbound

/-- Total-variation/ℓ¹ convergence of the root-label distribution of the
actual original selected isolated event. The missing off-tube label has
asymptotically zero mass because it is included in the true denominator. -/
theorem originalSelectedRootConditionalWeight_l1_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ => ∑' i : ℕ,
      |originalSelectedRootScaledMass hnonescape hne epsilon i /
          originalSelectedIsolatedScaledTotal hnonescape hne epsilon -
        isolatedSecondOrderCoefficient i /
          isolatedSecondOrderTotalCoefficient|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply normalized_by_external_total_l1
    (originalSelectedRootScaledMass hnonescape hne)
    isolatedSecondOrderCoefficient isolatedAggregateMajorant
    (originalSelectedIsolatedScaledTotal hnonescape hne)
    summable_isolatedAggregateMajorant summable_isolatedSecondOrderCoefficient
    isolatedSecondOrderCoefficient_nonneg isolatedSecondOrderTotalCoefficient_pos
    (originalSelectedRootScaledMass_tendsto hnonescape hne)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    intro i
    exact ⟨originalSelectedRootScaledMass_nonneg hnonescape hne epsilon i,
      originalSelectedRootScaledMass_le_majorant hnonescape hne
        (ne_of_gt hepsilon) i⟩
  · convert originalSelectedIsolatedLabelUnion_secondOrder_tendsto
      hnonescape hne using 1
    · funext epsilon
      rfl
    · rfl

theorem originalSelectedIsolatedPosteriorMass_eventually_pos
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 < originalSelectedIsolatedPosteriorMass hnonescape hne epsilon := by
  have hscaled : Tendsto
      (originalSelectedIsolatedScaledTotal hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 isolatedSecondOrderTotalCoefficient) := by
    convert originalSelectedIsolatedLabelUnion_secondOrder_tendsto
      hnonescape hne using 1
    funext epsilon
    rfl
  have hpositive : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 < originalSelectedIsolatedScaledTotal hnonescape hne epsilon :=
    hscaled.eventually (isOpen_Ioi.mem_nhds
      isolatedSecondOrderTotalCoefficient_pos)
  filter_upwards [hpositive, self_mem_nhdsWithin] with epsilon htotal hepsilon
  have hε : 0 < epsilon := hepsilon
  have hsource : 0 <
      ∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior := by
    have hscale : epsilon ^ 2 *
        originalSelectedIsolatedScaledTotal hnonescape hne epsilon =
        ∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior := by
      unfold originalSelectedIsolatedScaledTotal
      field_simp [hε.ne']
    rw [← hscale]
    exact mul_pos (sq_pos_of_pos hε) htotal
  rw [originalSelectedIsolatedPosteriorMass_eq_fullEvidenceRatio
    hnonescape hne hε]
  exact div_pos hsource (explicitFullGaussianEvidence_pos epsilon)

theorem originalSelectedRootConditionalWeight_eq_scaled
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i : ℕ) :
    originalSelectedRootConditionalWeight hnonescape hne epsilon i =
      originalSelectedRootScaledMass hnonescape hne epsilon i /
        originalSelectedIsolatedScaledTotal hnonescape hne epsilon := by
  have hnum :
      (∫ z in originalSelectedIsolatedTubePlaneSlice hnonescape hne
          (periodicIsolatedIndex i),
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior) =
        epsilon ^ 2 * originalSelectedRootScaledMass hnonescape hne epsilon i := by
    rw [originalSelectedIsolatedTube_likelihood_eq_scaledDensity
      hnonescape hne (periodicIsolatedIndex i) hepsilon]
    unfold originalSelectedRootScaledMass
    ring
  have hden :
      (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior) =
        epsilon ^ 2 * originalSelectedIsolatedScaledTotal
          hnonescape hne epsilon := by
    unfold originalSelectedIsolatedScaledTotal
    field_simp [hepsilon.ne']
  unfold originalSelectedRootConditionalWeight
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hepsilon.ne')

/-- The actual conditional root-label probabilities of the literal original
selected isolated event converge in ℓ¹ to the explicit coefficient law.
The off-tube remainder remains in the exact denominator. -/
theorem originalSelectedRootConditionalWeight_actual_l1_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ => ∑' i : ℕ,
      |originalSelectedRootConditionalWeight hnonescape hne epsilon i -
        isolatedSecondOrderCoefficient i /
          isolatedSecondOrderTotalCoefficient|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := originalSelectedRootConditionalWeight_l1_tendsto hnonescape hne
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  congr 1
  funext i
  rw [originalSelectedRootConditionalWeight_eq_scaled
    hnonescape hne hepsilon i]

theorem originalSelectedRootConditionalPosteriorWeight_l1_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ => ∑' i : ℕ,
      |originalSelectedRootConditionalPosteriorWeight hnonescape hne epsilon i -
        isolatedSecondOrderCoefficient i /
          isolatedSecondOrderTotalCoefficient|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := originalSelectedRootConditionalWeight_actual_l1_tendsto hnonescape hne
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  congr 1
  funext i
  rw [originalSelectedRootConditionalPosteriorWeight_eq_likelihoodRatio
    hnonescape hne hepsilon i]

#print axioms originalSelectedRootConditionalWeight_l1_tendsto
#print axioms originalSelectedRootConditionalWeight_actual_l1_tendsto
#print axioms originalSelectedRootConditionalPosteriorWeight_l1_tendsto
#print axioms originalSelectedIsolatedPosteriorMass_eventually_pos

end
end VPSP.N3PeriodicOriginalSelectedRootLabelL1_20260927
