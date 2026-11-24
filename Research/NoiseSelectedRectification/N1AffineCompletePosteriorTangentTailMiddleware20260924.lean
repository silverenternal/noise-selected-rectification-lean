import Research.NoiseSelectedRectification.N1AffineFullPosteriorCandidateUnionMiddleware20260924
import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924

/-!
# Tangent-tail middleware for the complete affine posterior

This file works with the literal complete physical numerator and the genuine
`residualPosteriorMeasure`.  It does not substitute the separately normalized
translated-raw coordinate law.

The global affine product coordinate has second coordinate equal to the
physical tangent coordinate.  Its expanding heads exhaust the plane.  The
complete numerator on the complementary tail is uniformly bounded, at every
positive noise level, by the compatible Gaussian prior tail.  After genuine
normalization the exact evidence factor remains visible.  A final set lemma
combines any compact-head tube containment with the tube-complement and
tangent-tail posterior masses.
-/

namespace VPSP.N1AffineCompletePosteriorTangentTailMiddleware20260924

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924
open VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The literal compact tangent-coordinate head in the registered global
normal/tangent coordinate.  No selected local chart occurs here. -/
def affineGlobalTangentHead (N : ℕ) : Set Plane :=
  {z | |(affineSheetGlobalProductCoordinate z).2| < (N : ℝ)}

/-- The closed complementary tangent tail. -/
def affineGlobalTangentTail (N : ℕ) : Set Plane :=
  {z | (N : ℝ) ≤ |(affineSheetGlobalProductCoordinate z).2|}

theorem measurableSet_affineGlobalTangentHead (N : ℕ) :
    MeasurableSet (affineGlobalTangentHead N) := by
  exact measurableSet_lt
    (((continuous_snd.comp continuous_affineSheetGlobalProductCoordinate).abs).measurable)
    measurable_const

theorem measurableSet_affineGlobalTangentTail (N : ℕ) :
    MeasurableSet (affineGlobalTangentTail N) := by
  exact measurableSet_le measurable_const
    (((continuous_snd.comp continuous_affineSheetGlobalProductCoordinate).abs).measurable)

theorem affineGlobalTangentHead_compl (N : ℕ) :
    (affineGlobalTangentHead N)ᶜ = affineGlobalTangentTail N := by
  ext z
  simp [affineGlobalTangentHead, affineGlobalTangentTail]

theorem affineGlobalTangentTail_zero :
    affineGlobalTangentTail 0 = (Set.univ : Set Plane) := by
  ext z
  simp [affineGlobalTangentTail]

theorem antitone_affineGlobalTangentTail :
    Antitone affineGlobalTangentTail := by
  intro i j hij z hz
  change (i : ℝ) ≤ |(affineSheetGlobalProductCoordinate z).2|
  change (j : ℝ) ≤ |(affineSheetGlobalProductCoordinate z).2| at hz
  exact le_trans (by exact_mod_cast hij) hz

theorem iInter_affineGlobalTangentTail_eq_empty :
    (⋂ N : ℕ, affineGlobalTangentTail N) = (∅ : Set Plane) := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨z, hz⟩
  obtain ⟨N, hN⟩ := exists_nat_gt |(affineSheetGlobalProductCoordinate z).2|
  have hmem : (N : ℝ) ≤ |(affineSheetGlobalProductCoordinate z).2| :=
    Set.mem_iInter.1 hz N
  exact (not_le_of_gt (by exact_mod_cast hN)) hmem

/-- Every finite compatible prior has vanishing mass outside expanding
literal tangent heads. -/
theorem tendsto_prior_affineGlobalTangentTail_zero
    (priorMeasure : Measure Plane) [IsFiniteMeasure priorMeasure] :
    Tendsto (fun N => priorMeasure (affineGlobalTangentTail N)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop
    (μ := priorMeasure)
    (fun N => (measurableSet_affineGlobalTangentTail N).nullMeasurableSet)
    antitone_affineGlobalTangentTail
    ⟨0, measure_ne_top priorMeasure (affineGlobalTangentTail 0)⟩
  rw [iInter_affineGlobalTangentTail_eq_empty] at h
  change Tendsto (priorMeasure ∘ affineGlobalTangentTail) atTop (𝓝 0)
  simpa only [measure_empty] using h

/-- At every positive noise level, the complete physical numerator tail is
bounded by the same compatible-prior tangent tail.  This is uniform in
`epsilon`; the only analytic input is the literal likelihood bound by one. -/
theorem affineCompletePhysicalNumeratorMeasure_tangentTail_le_prior
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (N : ℕ) :
    affineCompletePhysicalNumeratorMeasure prior epsilon
        (affineGlobalTangentTail N) ≤
      priorMeasure (affineGlobalTangentTail N) := by
  rw [← affineActualPhysicalNumeratorMeasure_eq_complete prior epsilon]
  unfold affineActualPhysicalNumeratorMeasure
  rw [withDensity_apply _ (measurableSet_affineGlobalTangentTail N)]
  calc
    (∫⁻ z in affineGlobalTangentTail N,
        ENNReal.ofReal (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
        ∂priorMeasure) ≤
        ∫⁻ _z in affineGlobalTangentTail N, (1 : ℝ≥0∞) ∂priorMeasure := by
      apply setLIntegral_mono measurable_const
      intro z hz
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (residualGaussianLikelihood_nonneg_le_one
          affineSheetNSRSSkeleton hepsilon z).2
    _ = priorMeasure (affineGlobalTangentTail N) := by simp

/-- The complete raw numerator itself has vanishing mass outside expanding
tangent heads at every positive noise.  Its finiteness is derived from the
same uniform prior domination, rather than assumed separately. -/
theorem tendsto_affineCompletePhysicalNumeratorMeasure_tangentTail_zero
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Tendsto (fun N => affineCompletePhysicalNumeratorMeasure prior epsilon
      (affineGlobalTangentTail N)) atTop (𝓝 0) := by
  let mu := affineCompletePhysicalNumeratorMeasure prior epsilon
  have hfinite : mu Set.univ < ∞ := by
    have hle := affineCompletePhysicalNumeratorMeasure_tangentTail_le_prior
      prior hepsilon 0
    rw [affineGlobalTangentTail_zero] at hle
    exact lt_of_le_of_lt hle (measure_lt_top priorMeasure Set.univ)
  letI : IsFiniteMeasure mu := ⟨hfinite⟩
  exact tendsto_prior_affineGlobalTangentTail_zero mu

/-- The genuine normalized posterior tail retains the exact inverse complete
evidence.  This is the strongest consequence of likelihood domination alone;
uniformity as `epsilon -> 0+` needs a matching normal-factor cancellation or
an evidence-scaled tail estimate. -/
theorem residualPosteriorMeasure_tangentTail_le_invEvidence_mul_prior
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (N : ℕ) :
    residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon
        (affineGlobalTangentTail N) ≤
      (affineCompletePhysicalNumeratorMeasure prior epsilon Set.univ)⁻¹ *
        priorMeasure (affineGlobalTangentTail N) := by
  rw [residualPosteriorMeasure_eq_affineNormalize_completeNumerator
    prior hepsilon]
  unfold VPSP.N1AffineVariableCorrectionNormalizedTransport20260924.affineNormalizeMeasure
  rw [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left'
    (affineCompletePhysicalNumeratorMeasure_tangentTail_le_prior
      prior hepsilon N) _

/-- For each fixed positive noise, the genuine full posterior mass outside
the expanding literal tangent head tends to zero. -/
theorem tendsto_residualPosteriorMeasure_tangentTail_zero
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Tendsto (fun N => residualPosteriorMeasure affineSheetNSRSSkeleton
      priorMeasure epsilon (affineGlobalTangentTail N)) atTop (𝓝 0) := by
  letI : IsProbabilityMeasure
      (residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility priorMeasure hepsilon
  exact tendsto_prior_affineGlobalTangentTail_zero
    (residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon)

/-- A compact-head tube containment splits the candidate complement into
exactly two admissible errors: the tube complement and the tangent tail. -/
theorem measure_candidateCompl_le_tubeCompl_add_tangentTail
    (mu : Measure Plane) {candidate tube : Set Plane} (N : ℕ)
    (hcandidate : MeasurableSet candidate) (htube : MeasurableSet tube)
    (hcontain : tube ∩ affineGlobalTangentHead N ⊆ candidate) :
    mu candidateᶜ ≤ mu tubeᶜ + mu (affineGlobalTangentTail N) := by
  have hsubset : candidateᶜ ⊆ tubeᶜ ∪ affineGlobalTangentTail N := by
    intro z hz
    by_cases hztube : z ∈ tube
    · have hznothead : z ∉ affineGlobalTangentHead N := by
        intro hzhead
        exact hz (hcontain ⟨hztube, hzhead⟩)
      exact Or.inr (by
        rw [← affineGlobalTangentHead_compl N]
        exact hznothead)
    · exact Or.inl hztube
  exact le_trans (measure_mono hsubset)
    (measure_union_le tubeᶜ (affineGlobalTangentTail N))

/-- The preceding split specialized to the genuine complete physical
posterior.  It is the direct handoff expected from a compact-head tube
containment theorem. -/
theorem residualPosterior_candidateCompl_le_tubeCompl_add_tangentTail
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (epsilon : ℝ) {candidate tube : Set Plane} (N : ℕ)
    (hcandidate : MeasurableSet candidate) (htube : MeasurableSet tube)
    (hcontain : tube ∩ affineGlobalTangentHead N ⊆ candidate) :
    residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon candidateᶜ ≤
      residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon tubeᶜ +
        residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon
          (affineGlobalTangentTail N) := by
  exact measure_candidateCompl_le_tubeCompl_add_tangentTail
    _ N hcandidate htube hcontain

end
end VPSP.N1AffineCompletePosteriorTangentTailMiddleware20260924

#print axioms VPSP.N1AffineCompletePosteriorTangentTailMiddleware20260924.tendsto_prior_affineGlobalTangentTail_zero
#print axioms VPSP.N1AffineCompletePosteriorTangentTailMiddleware20260924.affineCompletePhysicalNumeratorMeasure_tangentTail_le_prior
#print axioms VPSP.N1AffineCompletePosteriorTangentTailMiddleware20260924.tendsto_affineCompletePhysicalNumeratorMeasure_tangentTail_zero
#print axioms VPSP.N1AffineCompletePosteriorTangentTailMiddleware20260924.residualPosteriorMeasure_tangentTail_le_invEvidence_mul_prior
#print axioms VPSP.N1AffineCompletePosteriorTangentTailMiddleware20260924.tendsto_residualPosteriorMeasure_tangentTail_zero
#print axioms VPSP.N1AffineCompletePosteriorTangentTailMiddleware20260924.measure_candidateCompl_le_tubeCompl_add_tangentTail
