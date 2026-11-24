import Research.NoiseSelectedRectification.R7TaggedRealDensityMassAtoms20260923
import Research.NoiseSelectedRectification.R7PhysicalPosteriorCoordinateTVBridge20260923
import Research.NoiseSelectedRectification.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
import Research.NoiseSelectedRectification.R7SelectedRootCriticalPositivity20260923

/-!
# R7 tagged natural-reference real-density `L¹` partition

Blueprint: the full and selected-root tagged laws already have exact
`withDensity` descriptions on the same natural tagged reference.  Pointwise
ENNReal finiteness permits passage to real densities.  We split the absolute
density discrepancy over the literal tagged head and its complement; the head
renormalization correction and omitted complement each equal the literal
physical omitted posterior mass.  This proves only the project's
`physicalDensityTV` (half real-density `L¹`) functional; it makes no claim
about Mathlib signed-measure/setwise total variation.
-/
namespace VPSP.R7TaggedNaturalReferenceL1Partition20260923

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped ENNReal
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
  VPSP.R7TaggedTargetCommonReference20260923
  VPSP.R7TaggedDensityFiniteness20260923
  VPSP.R7TaggedRealDensityMassAtoms20260923
  VPSP.R7TaggedComplementMassTransport20260923
  VPSP.R7SelectedRootTaggedHeadPreimage20260923
  VPSP.R7SelectedRootPhysicalHeadCandidate20260923
  VPSP.R7SelectedRootConditionalCandidateTV20260923
  VPSP.R7FullPosteriorCoordinateBridge20260923
  VPSP.R7ScalarPhysicalPosteriorObjects20260923
  VPSP.R7SelectedRootTaggedRestrictionTransport20260923
  VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
noncomputable section

private lemma measurable_Q (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measurable (Q L beta T n) := by
  unfold Q
  exact ((measD L beta).indicator (measurableSet_r7TaggedSelectedRootHead T n)).const_smul _

/-- The full tagged real density is integrable on its natural (generally
singular with respect to ambient 3D Lebesgue) reference. -/
theorem integrable_D_toReal (L beta : ℝ) :
    Integrable (fun a => (D L beta a).toReal) r7TaggedTargetReference := by
  apply integrable_toReal_of_lintegral_ne_top (measD L beta).aemeasurable
  rw [← setLIntegral_univ, ← withDensity_apply (D L beta) MeasurableSet.univ,
    ← full L beta, r7NormalizedFullTaggedTargetMeasure_univ]
  norm_num

/-- Under positive raw selected-head mass, the actual tagged candidate real
 density is integrable on exactly the same reference. -/
theorem integrable_Q_toReal (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (h : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    Integrable (fun a => (Q L beta T n a).toReal) r7TaggedTargetReference := by
  apply integrable_toReal_of_lintegral_ne_top (measurable_Q L beta T n).aemeasurable
  rw [← setLIntegral_univ, ← withDensity_apply (Q L beta T n) MeasurableSet.univ,
    ← cand L beta T n h]
  rw [Measure.map_apply (measurable_r7PhysicalToTaggedMap L beta) MeasurableSet.univ]
  simp only [Set.preimage_univ]
  rw [r7SelectedRootPhysicalCandidateMeasure_univ L beta T n h]
  norm_num

private lemma integral_D_toReal_on_taggedHead_eq_mass (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (∫ a in r7TaggedSelectedRootHead T n, (D L beta a).toReal
      ∂r7TaggedTargetReference) =
      (r7NormalizedFullTaggedTargetMeasure L beta
        (r7TaggedSelectedRootHead T n)).toReal := by
  rw [integral_toReal ((measD L beta).aemeasurable.restrict)
    (ae_restrict_of_ae (Filter.Eventually.of_forall fun a =>
      lt_top_iff_ne_top.mpr (D_ne_top L beta a)))]
  rw [← withDensity_apply (D L beta) (measurableSet_r7TaggedSelectedRootHead T n),
    ← full L beta]

private lemma taggedHead_mass_toReal_pos (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (h : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    0 < (r7NormalizedFullTaggedTargetMeasure L beta
      (r7TaggedSelectedRootHead T n)).toReal := by
  apply ENNReal.toReal_pos
    (ne_of_gt (taggedHead_mass_pos_of_rawHead_pos L beta T n h))
  have hfin : r7NormalizedFullTaggedTargetMeasure L beta
      (r7TaggedSelectedRootHead T n) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (by
      rw [r7NormalizedFullTaggedTargetMeasure_univ L beta]
      norm_num)
  exact ne_of_lt hfin

private lemma taggedHead_mass_toReal_le_one (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (r7NormalizedFullTaggedTargetMeasure L beta
      (r7TaggedSelectedRootHead T n)).toReal ≤ 1 := by
  calc
    (r7NormalizedFullTaggedTargetMeasure L beta
        (r7TaggedSelectedRootHead T n)).toReal ≤
      (r7NormalizedFullTaggedTargetMeasure L beta Set.univ).toReal :=
        ENNReal.toReal_mono (by
          rw [r7NormalizedFullTaggedTargetMeasure_univ L beta]
          norm_num) (measure_mono (subset_univ _))
    _ = 1 := by rw [r7NormalizedFullTaggedTargetMeasure_univ L beta]; norm_num

private lemma Q_toReal_on_taggedHead (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (h : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n)
    {a : (ℝ × ℝ) × ℝ} (ha : a ∈ r7TaggedSelectedRootHead T n) :
    (Q L beta T n a).toReal = (D L beta a).toReal /
      (r7NormalizedFullTaggedTargetMeasure L beta
        (r7TaggedSelectedRootHead T n)).toReal := by
  unfold Q
  change (((r7NormalizedFullTaggedTargetMeasure L beta
    (r7TaggedSelectedRootHead T n))⁻¹ *
      (r7TaggedSelectedRootHead T n).indicator (D L beta) a)).toReal = _
  rw [Set.indicator_of_mem ha, ENNReal.toReal_mul, ENNReal.toReal_inv]
  ring

private lemma Q_toReal_on_taggedHead_compl (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    {a : (ℝ × ℝ) × ℝ} (ha : a ∉ r7TaggedSelectedRootHead T n) :
    (Q L beta T n a).toReal = 0 := by
  simp [Q, ha]

private lemma norm_D_sub_Q_on_taggedHead (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (h : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n)
    {a : (ℝ × ℝ) × ℝ} (ha : a ∈ r7TaggedSelectedRootHead T n) :
    ‖(D L beta a).toReal - (Q L beta T n a).toReal‖ =
      (D L beta a).toReal *
        (1 / (r7NormalizedFullTaggedTargetMeasure L beta
          (r7TaggedSelectedRootHead T n)).toReal - 1) := by
  rw [Q_toReal_on_taggedHead L beta T n h ha]
  have hc : 0 ≤ (D L beta a).toReal *
      (1 / (r7NormalizedFullTaggedTargetMeasure L beta
        (r7TaggedSelectedRootHead T n)).toReal - 1) :=
    mul_nonneg ENNReal.toReal_nonneg (by
      have hinv := one_le_one_div (taggedHead_mass_toReal_pos L beta T n h)
        (taggedHead_mass_toReal_le_one L beta T n)
      linarith)
  have heq : (D L beta a).toReal - (D L beta a).toReal /
      (r7NormalizedFullTaggedTargetMeasure L beta
        (r7TaggedSelectedRootHead T n)).toReal =
      -((D L beta a).toReal *
        (1 / (r7NormalizedFullTaggedTargetMeasure L beta
          (r7TaggedSelectedRootHead T n)).toReal - 1)) := by
    ring
  rw [heq, norm_neg, Real.norm_eq_abs, abs_of_nonneg hc]

private lemma norm_D_sub_Q_on_taggedHead_compl (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    {a : (ℝ × ℝ) × ℝ} (ha : a ∉ r7TaggedSelectedRootHead T n) :
    ‖(D L beta a).toReal - (Q L beta T n a).toReal‖ = (D L beta a).toReal := by
  rw [Q_toReal_on_taggedHead_compl L beta T n ha, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg]
  exact ENNReal.toReal_nonneg

/-- The exact real-density `L¹` partition on the tagged natural reference.
Both terms are transported to the literal physical omitted posterior mass. -/
theorem integral_norm_D_sub_Q_eq_two_mul_physicalOmittedMass
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (h : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    (∫ a, ‖(D L beta a).toReal - (Q L beta T n a).toReal‖
      ∂r7TaggedTargetReference) =
      2 * (scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
  have hi := (integrable_D_toReal L beta).sub (integrable_Q_toReal L beta T n h) |>.norm
  change (∫ a, ‖((fun a => (D L beta a).toReal) -
    (fun a => (Q L beta T n a).toReal)) a‖ ∂r7TaggedTargetReference) = _
  rw [← integral_add_compl (measurableSet_r7TaggedSelectedRootHead T n) hi]
  simp only [Pi.sub_apply]
  rw [show (∫ (a : (ℝ × ℝ) × ℝ) in r7TaggedSelectedRootHead T n,
      ‖(D L beta a).toReal - (Q L beta T n a).toReal‖
      ∂r7TaggedTargetReference) =
      ∫ a in r7TaggedSelectedRootHead T n, (D L beta a).toReal *
        (1 / (r7NormalizedFullTaggedTargetMeasure L beta
          (r7TaggedSelectedRootHead T n)).toReal - 1) ∂r7TaggedTargetReference by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := r7TaggedTargetReference)
        (measurableSet_r7TaggedSelectedRootHead T n)] with a ha
      exact norm_D_sub_Q_on_taggedHead L beta T n h ha]
  rw [show (∫ (a : (ℝ × ℝ) × ℝ) in (r7TaggedSelectedRootHead T n)ᶜ,
      ‖(D L beta a).toReal - (Q L beta T n a).toReal‖
      ∂r7TaggedTargetReference) =
      ∫ a in (r7TaggedSelectedRootHead T n)ᶜ, (D L beta a).toReal
        ∂r7TaggedTargetReference by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := r7TaggedTargetReference)
        (measurableSet_r7TaggedSelectedRootHead T n).compl] with a ha
      exact norm_D_sub_Q_on_taggedHead_compl L beta T n ha]
  rw [integral_mul_const, integral_D_toReal_on_taggedHead_eq_mass,
    integral_D_toReal_on_taggedHead_compl_eq_physicalOmittedMass]
  have hsplit := integral_add_compl (measurableSet_r7TaggedSelectedRootHead T n)
    (integrable_D_toReal L beta)
  rw [integral_D_toReal_on_taggedHead_eq_mass,
    integral_D_toReal_on_taggedHead_compl_eq_physicalOmittedMass,
    integral_D_toReal_eq_one L beta] at hsplit
  have hp := taggedHead_mass_toReal_pos L beta T n h
  field_simp [ne_of_gt hp]
  linarith

/-- The tagged common-reference density functional is exactly the physical
posterior mass omitted by the literal selected root head. -/
theorem physicalDensityTV_tagged_D_Q_eq_physicalOmittedMass
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (h : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    physicalDensityTV r7TaggedTargetReference
      (fun a => (D L beta a).toReal) (fun a => (Q L beta T n a).toReal) =
      (scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
  unfold physicalDensityTV
  rw [integral_norm_D_sub_Q_eq_two_mul_physicalOmittedMass L beta T n h]
  ring

/-- Along positive critical-root successors, the full tagged target density
and the actual selected-head candidate converge in the tagged density-TV
functional. -/
theorem tendsto_physicalDensityTV_tagged_D_Q_critical_succ_zero
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      physicalDensityTV r7TaggedTargetReference
        (fun a => (D (n + 1 : ℕ) ((1 : ℝ) / 2) a).toReal)
        (fun a => (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1) a).toReal))
      atTop (𝓝 0) := by
  have htail := VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923.tendsto_scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_zero T hT_nonneg hroot
  have hcomp := htail.comp (tendsto_add_atTop_nat 1)
  convert hcomp using 1
  funext n
  have hp := VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_succ ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
      T hT_nonneg hroot n
  rw [physicalDensityTV_tagged_D_Q_eq_physicalOmittedMass
    ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T (n + 1) hp]
  rfl

end
end VPSP.R7TaggedNaturalReferenceL1Partition20260923

#print axioms VPSP.R7TaggedNaturalReferenceL1Partition20260923.integrable_D_toReal
#print axioms VPSP.R7TaggedNaturalReferenceL1Partition20260923.integrable_Q_toReal
#print axioms VPSP.R7TaggedNaturalReferenceL1Partition20260923.integral_norm_D_sub_Q_eq_two_mul_physicalOmittedMass
#print axioms VPSP.R7TaggedNaturalReferenceL1Partition20260923.physicalDensityTV_tagged_D_Q_eq_physicalOmittedMass
#print axioms VPSP.R7TaggedNaturalReferenceL1Partition20260923.tendsto_physicalDensityTV_tagged_D_Q_critical_succ_zero
