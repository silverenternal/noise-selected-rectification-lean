import Research.NoiseSelectedRectification.R7SelectedRootCommonReferenceDensity20260923
import Research.NoiseSelectedRectification.R7PhysicalPosteriorCoordinateTVBridge20260923

/-!
# R7 common-reference density partition atoms

The first exact partition atom identifies the literal real raw-density mass on
the selected head with the named raw-head measure mass.
-/

namespace VPSP.R7SelectedRootDensityPartition20260923

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7PhysicalNormalizerPhaseBridge20260918
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootCommonReferenceDensity20260923
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
open VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
noncomputable section

theorem integral_scalarPhysicalRawDensity_on_selectedRootHead_eq_rawHeadMass_toReal
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (∫ z in r7SelectedRootPhysicalHead T n,
      scalarPhysicalRawDensity L beta z ∂scalarPhysicalReferenceMeasure) =
      (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae]
  · unfold r7SelectedRootPhysicalRawHeadMass scalarPhysicalRawMeasure
    rw [withDensity_apply _ (measurableSet_r7SelectedRootPhysicalHead T n)]
  · exact ae_of_all _ fun z => (scalarPhysicalRawDensity_pos L beta z).le
  · exact (measurable_scalarPhysicalRawDensity L beta).aestronglyMeasurable.restrict

/-- On the selected head, the density discrepancy has the sign dictated by
`rawHeadMass ≤ globalNormalizer`; its absolute value is therefore explicit. -/
theorem norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_on_head
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n)
    {z : ℝ × ℝ} (hz : z ∈ r7SelectedRootPhysicalHead T n) :
    ‖scalarPhysicalPosteriorDensity L beta z -
        r7SelectedRootPhysicalCandidateDensity L beta T n z‖ =
      scalarPhysicalRawDensity L beta z *
        (1 / (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal -
          1 / scalarPhysicalIteratedNormalizer L beta) := by
  have hm : 0 < (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal :=
    ENNReal.toReal_pos (ne_of_gt hmass)
      (ne_of_lt (r7SelectedRootPhysicalRawHeadMass_lt_top L beta T n))
  have hZ : 0 < scalarPhysicalIteratedNormalizer L beta :=
    scalarPhysicalIteratedNormalizer_pos L beta
  have hmZ : (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal ≤
      scalarPhysicalIteratedNormalizer L beta :=
    r7SelectedRootPhysicalRawHeadMass_toReal_le_globalNormalizer L beta T n
  have hinv : 1 / scalarPhysicalIteratedNormalizer L beta ≤
      1 / (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal :=
    one_div_le_one_div_of_le hm hmZ
  have heq : scalarPhysicalPosteriorDensity L beta z -
      r7SelectedRootPhysicalCandidateDensity L beta T n z =
      -(scalarPhysicalRawDensity L beta z *
        (1 / (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal -
          1 / scalarPhysicalIteratedNormalizer L beta)) := by
    unfold scalarPhysicalPosteriorDensity r7SelectedRootPhysicalCandidateDensity
    rw [if_pos hz]
    ring
  rw [heq, norm_neg, Real.norm_eq_abs, abs_of_nonneg]
  apply mul_nonneg
  · exact (scalarPhysicalRawDensity_pos L beta z).le
  · linarith


/-- Off the selected head, the candidate density vanishes, so the absolute
common-reference discrepancy is exactly the full posterior density. -/
theorem norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_on_compl
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    {z : ℝ × ℝ} (hz : z ∉ r7SelectedRootPhysicalHead T n) :
    ‖scalarPhysicalPosteriorDensity L beta z -
        r7SelectedRootPhysicalCandidateDensity L beta T n z‖ =
      scalarPhysicalPosteriorDensity L beta z := by
  rw [show r7SelectedRootPhysicalCandidateDensity L beta T n z = 0 by
    simp [r7SelectedRootPhysicalCandidateDensity, hz]]
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg]
  exact scalarPhysicalPosteriorDensity_nonneg L beta z

/-- The full normalized posterior density is integrable on its literal
common reference. -/
theorem integrable_scalarPhysicalPosteriorDensity
    (L beta : ℝ) :
    Integrable (scalarPhysicalPosteriorDensity L beta) scalarPhysicalReferenceMeasure := by
  exact (integrable_scalarPhysicalRawDensity L beta).div_const
    (scalarPhysicalIteratedNormalizer L beta)

/-- A positive selected-head candidate density is integrable on the same
literal reference. -/
theorem integrable_r7SelectedRootPhysicalCandidateDensity
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    Integrable (r7SelectedRootPhysicalCandidateDensity L beta T n)
      scalarPhysicalReferenceMeasure := by
  classical
  let m := (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal
  have hm : m ≠ 0 := by
    exact ne_of_gt (ENNReal.toReal_pos (ne_of_gt hmass)
      (ne_of_lt (r7SelectedRootPhysicalRawHeadMass_lt_top L beta T n)))
  have hi := (integrable_scalarPhysicalRawDensity L beta).indicator
    (measurableSet_r7SelectedRootPhysicalHead T n)
  change Integrable (fun z => if z ∈ r7SelectedRootPhysicalHead T n then
    scalarPhysicalRawDensity L beta z / m else 0) scalarPhysicalReferenceMeasure
  convert hi.div_const m using 1
  funext z
  by_cases hz : z ∈ r7SelectedRootPhysicalHead T n <;> simp [Set.indicator, hz]

/-- The density discrepancy is integrable, allowing an exact split over the
literal selected head and its complement. -/
theorem integrable_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    Integrable (fun z => ‖scalarPhysicalPosteriorDensity L beta z -
      r7SelectedRootPhysicalCandidateDensity L beta T n z‖)
      scalarPhysicalReferenceMeasure := by
  exact (integrable_scalarPhysicalPosteriorDensity L beta).sub
    (integrable_r7SelectedRootPhysicalCandidateDensity L beta T n hmass) |>.norm

/-- Exact head/complement partition of the common-reference absolute density
discrepancy. -/
theorem integral_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_eq_head_add_compl
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    (∫ z, ‖scalarPhysicalPosteriorDensity L beta z -
      r7SelectedRootPhysicalCandidateDensity L beta T n z‖
      ∂scalarPhysicalReferenceMeasure) =
    (∫ z in r7SelectedRootPhysicalHead T n,
      scalarPhysicalRawDensity L beta z *
        (1 / (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal -
          1 / scalarPhysicalIteratedNormalizer L beta)
      ∂scalarPhysicalReferenceMeasure) +
    (∫ z in (r7SelectedRootPhysicalHead T n)ᶜ,
      scalarPhysicalPosteriorDensity L beta z
      ∂scalarPhysicalReferenceMeasure) := by
  let H := r7SelectedRootPhysicalHead T n
  let d := fun z => ‖scalarPhysicalPosteriorDensity L beta z -
    r7SelectedRootPhysicalCandidateDensity L beta T n z‖
  have hd : Integrable d scalarPhysicalReferenceMeasure :=
    integrable_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity L beta T n hmass
  have hsplit := integral_add_compl (measurableSet_r7SelectedRootPhysicalHead T n) hd
  rw [← hsplit]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := scalarPhysicalReferenceMeasure)
      (measurableSet_r7SelectedRootPhysicalHead T n)] with z hz
    exact norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_on_head L beta T n hmass hz
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := scalarPhysicalReferenceMeasure)
      (measurableSet_r7SelectedRootPhysicalHead T n).compl] with z hz
    exact norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_on_compl L beta T n hz

/-- The common-reference integral of the full posterior density on any
measurable set is exactly the corresponding physical posterior mass. -/
theorem integral_scalarPhysicalPosteriorDensity_on_eq_posteriorMeasure_toReal
    (L beta : ℝ) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    (∫ z in s, scalarPhysicalPosteriorDensity L beta z
      ∂scalarPhysicalReferenceMeasure) =
      (scalarPhysicalPosteriorMeasure L beta s).toReal := by
  unfold scalarPhysicalReferenceMeasure
  rw [integral_eq_lintegral_of_nonneg_ae]
  · unfold scalarPhysicalPosteriorMeasure
    rw [withDensity_apply _ hs]
  · exact ae_of_all _ fun z => scalarPhysicalPosteriorDensity_nonneg L beta z
  · exact (measurable_scalarPhysicalRawDensity L beta).div measurable_const
      |>.aestronglyMeasurable.restrict

/-- After splitting over the literal head, the common-reference absolute
integral is an explicit head correction plus the actual omitted posterior
mass. -/
theorem integral_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_eq_headCorrection_add_omittedMass
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    (∫ z, ‖scalarPhysicalPosteriorDensity L beta z -
      r7SelectedRootPhysicalCandidateDensity L beta T n z‖
      ∂scalarPhysicalReferenceMeasure) =
      (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal *
        (1 / (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal -
          1 / scalarPhysicalIteratedNormalizer L beta) +
      (scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
  rw [integral_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_eq_head_add_compl
    L beta T n hmass]
  rw [integral_mul_const,
    integral_scalarPhysicalRawDensity_on_selectedRootHead_eq_rawHeadMass_toReal,
    integral_scalarPhysicalPosteriorDensity_on_eq_posteriorMeasure_toReal L beta
      (r7SelectedRootPhysicalHead T n)ᶜ
      (measurableSet_r7SelectedRootPhysicalHead T n).compl]

/-- The posterior mass omitted by the selected head is the elementary
normalization remainder `1 - rawHeadMass / globalNormalizer`. -/
theorem scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_one_sub_rawHead_div_globalNormalizer
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (scalarPhysicalPosteriorMeasure L beta
      (r7SelectedRootPhysicalHead T n)ᶜ).toReal =
      1 - (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal /
        scalarPhysicalIteratedNormalizer L beta := by
  let H := r7SelectedRootPhysicalHead T n
  have hsplit := integral_add_compl (measurableSet_r7SelectedRootPhysicalHead T n)
    (integrable_scalarPhysicalPosteriorDensity L beta)
  have hhead : (∫ z in H, scalarPhysicalPosteriorDensity L beta z
      ∂scalarPhysicalReferenceMeasure) =
      (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal /
        scalarPhysicalIteratedNormalizer L beta := by
    unfold scalarPhysicalPosteriorDensity
    rw [integral_div,
      integral_scalarPhysicalRawDensity_on_selectedRootHead_eq_rawHeadMass_toReal]
  have hcompl := integral_scalarPhysicalPosteriorDensity_on_eq_posteriorMeasure_toReal
    L beta Hᶜ (measurableSet_r7SelectedRootPhysicalHead T n).compl
  rw [hhead, hcompl] at hsplit
  have htotal : (∫ z, scalarPhysicalPosteriorDensity L beta z
      ∂scalarPhysicalReferenceMeasure) = 1 :=
    integral_scalarPhysicalPosteriorDensity_eq_one L beta
  rw [htotal] at hsplit
  linarith

/-- The head correction in the exact common-reference density partition is
itself the omitted posterior mass. -/
theorem selectedRoot_headCorrection_eq_omittedPosteriorMass
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal *
        (1 / (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal -
          1 / scalarPhysicalIteratedNormalizer L beta) =
      (scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
  rw [scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_one_sub_rawHead_div_globalNormalizer]
  have hm : 0 < (r7SelectedRootPhysicalRawHeadMass L beta T n).toReal :=
    ENNReal.toReal_pos (ne_of_gt hmass)
      (ne_of_lt (r7SelectedRootPhysicalRawHeadMass_lt_top L beta T n))
  have hZ : 0 < scalarPhysicalIteratedNormalizer L beta :=
    scalarPhysicalIteratedNormalizer_pos L beta
  field_simp [ne_of_gt hm, ne_of_gt hZ]

/-- The actual full-posterior and selected-head-candidate densities have
exact common-reference `L¹` discrepancy twice the literal omitted posterior
mass. -/
theorem integral_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_eq_two_mul_omittedPosteriorMass
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    (∫ z, ‖scalarPhysicalPosteriorDensity L beta z -
      r7SelectedRootPhysicalCandidateDensity L beta T n z‖
      ∂scalarPhysicalReferenceMeasure) =
      2 * (scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
  rw [integral_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_eq_headCorrection_add_omittedMass
    L beta T n hmass,
    selectedRoot_headCorrection_eq_omittedPosteriorMass L beta T n hmass]
  ring

/-- Therefore the density-form total variation on the literal common physical
reference is exactly the selected-head omitted posterior probability. -/
theorem physicalDensityTV_scalarPhysicalPosterior_candidate_eq_omittedPosteriorMass
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    physicalDensityTV scalarPhysicalReferenceMeasure
      (scalarPhysicalPosteriorDensity L beta)
      (r7SelectedRootPhysicalCandidateDensity L beta T n) =
      (scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
  unfold physicalDensityTV
  rw [integral_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_eq_two_mul_omittedPosteriorMass
    L beta T n hmass]
  ring

/-- Along positive critical-root cutoffs, the actual full physical posterior
and its separately normalized selected-head candidate converge in the literal
common-reference density-TV functional. -/
theorem tendsto_physicalDensityTV_scalarPhysicalPosterior_candidate_critical_succ_zero
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      physicalDensityTV scalarPhysicalReferenceMeasure
        (scalarPhysicalPosteriorDensity (n + 1 : ℕ) ((1 : ℝ) / 2))
        (r7SelectedRootPhysicalCandidateDensity (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1)))
      atTop (𝓝 0) := by
  have htail := tendsto_scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_zero
    T hT_nonneg hroot
  have hcomp := htail.comp (tendsto_add_atTop_nat 1)
  convert hcomp using 1
  funext n
  have hp := VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_succ
    ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot n
  rw [physicalDensityTV_scalarPhysicalPosterior_candidate_eq_omittedPosteriorMass
    ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T (n + 1) hp]
  rfl

end
end VPSP.R7SelectedRootDensityPartition20260923

#print axioms VPSP.R7SelectedRootDensityPartition20260923.integral_scalarPhysicalRawDensity_on_selectedRootHead_eq_rawHeadMass_toReal
#print axioms VPSP.R7SelectedRootDensityPartition20260923.norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_on_head
#print axioms VPSP.R7SelectedRootDensityPartition20260923.norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_on_compl
#print axioms VPSP.R7SelectedRootDensityPartition20260923.integrable_scalarPhysicalPosteriorDensity
#print axioms VPSP.R7SelectedRootDensityPartition20260923.integrable_r7SelectedRootPhysicalCandidateDensity
#print axioms VPSP.R7SelectedRootDensityPartition20260923.integrable_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity
#print axioms VPSP.R7SelectedRootDensityPartition20260923.integral_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_eq_head_add_compl
#print axioms VPSP.R7SelectedRootDensityPartition20260923.integral_scalarPhysicalPosteriorDensity_on_eq_posteriorMeasure_toReal
#print axioms VPSP.R7SelectedRootDensityPartition20260923.integral_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_eq_headCorrection_add_omittedMass
#print axioms VPSP.R7SelectedRootDensityPartition20260923.scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_one_sub_rawHead_div_globalNormalizer
#print axioms VPSP.R7SelectedRootDensityPartition20260923.selectedRoot_headCorrection_eq_omittedPosteriorMass
#print axioms VPSP.R7SelectedRootDensityPartition20260923.integral_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_eq_two_mul_omittedPosteriorMass
#print axioms VPSP.R7SelectedRootDensityPartition20260923.physicalDensityTV_scalarPhysicalPosterior_candidate_eq_omittedPosteriorMass
#print axioms VPSP.R7SelectedRootDensityPartition20260923.tendsto_physicalDensityTV_scalarPhysicalPosterior_candidate_critical_succ_zero
