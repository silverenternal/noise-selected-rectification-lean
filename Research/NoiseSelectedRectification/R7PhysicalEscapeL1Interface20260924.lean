import Research.NoiseSelectedRectification.R7EscapeL1BaseTransport20260924
import Research.NoiseSelectedRectification.R7CriticalFullPosteriorEscapeDensity20260924
import Research.NoiseSelectedRectification.R7PhysicalSelectedCandidateEscapeDensity20260924
import Research.NoiseSelectedRectification.R7PhysicalCoordinateL1CriticalEndpoint20260923
import Research.NoiseSelectedRectification.R7CriticalRootSelection20260924

/-!
# R7 literal physical-to-escape density `L¹` interface

This module composes the exact literal physical/tagged density agreement, the
normal-marginal `L¹` contraction, and the checked square/sign-to-escape change
of variables.  The resulting estimate is valid at every positive escape
scale.  Consequently it also handles the moving manuscript scale along the
critical successor sequence.

Marginalisation is only contractive, so the interface states the mathematically
valid inequality rather than an unsupported physical/escape equality.
-/

namespace VPSP.R7PhysicalEscapeL1Interface20260924

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7AEInverseFactor20260924
open VPSP.R7EscapeL1BaseTransport20260924
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
open VPSP.R7PhysicalTaggedDensityL1Agreement20260924
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootCommonReferenceDensity20260923
open VPSP.R7SelectedRootDensityPartition20260923
open VPSP.R7CriticalManuscriptCutoffAlignment20260924
open VPSP.R7PhysicalCoordinateL1CriticalEndpoint20260923
open VPSP.R7SelectedRootCriticalPositivity20260923
open VPSP.R7CriticalLogTailEndpointComposition20260923
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalRootSelection20260924
noncomputable section

/-- For the literal R7 posterior/candidate pair, escape-coordinate
marginalisation cannot increase the density half-`L¹` discrepancy.  Both the
physical and escape reference measures, both densities, and the escape scale
are the concrete project objects. -/
theorem escapeDensityTV_le_physicalDensityTV
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hA : 0 < A) (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    physicalDensityTV
      (escapePositiveReference.withDensity (escapeSquareLogDensity A))
      (fun z => (escapeInverseDensity A (taggedNormalMarginal (D L beta)) z).toReal)
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal (Q L beta T n)) z).toReal) ≤
    physicalDensityTV scalarPhysicalReferenceMeasure
      (scalarPhysicalPosteriorDensity L beta)
      (r7SelectedRootPhysicalCandidateDensity L beta T n) := by
  have hcontract := integral_norm_escapeInverseDensity_D_sub_Q_toReal_le
    L beta A T n hA hhead
  unfold physicalDensityTV
  calc
    (1 / 2 : ℝ) *
        (∫ z, ‖(escapeInverseDensity A (taggedNormalMarginal (D L beta)) z).toReal -
          (escapeInverseDensity A
            (taggedNormalMarginal (Q L beta T n)) z).toReal‖
          ∂(escapePositiveReference.withDensity (escapeSquareLogDensity A))) ≤
      (1 / 2 : ℝ) *
        (∫ a, ‖(D L beta a).toReal - (Q L beta T n a).toReal‖
          ∂VPSP.R7TaggedTargetCommonReference20260923.r7TaggedTargetReference) :=
      mul_le_mul_of_nonneg_left hcontract (by norm_num)
    _ = (1 / 2 : ℝ) *
        (∫ z, ‖scalarPhysicalPosteriorDensity L beta z -
          r7SelectedRootPhysicalCandidateDensity L beta T n z‖
          ∂scalarPhysicalReferenceMeasure) := by
      exact congrArg id (physicalDensityTV_physical_eq_tagged_natural
        L beta T n hhead).symm

/-- At each critical successor, the moving-scale escape-density error is
bounded by the exact equation-(49) post-root tail divided by its physical
normalizer. -/
theorem escapeDensityTV_criticalManuscriptScale_succ_le_tail_div_K
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (n : ℕ) :
    let A := criticalManuscriptEscapeScale (T (n + 1))
    physicalDensityTV
      (escapePositiveReference.withDensity (escapeSquareLogDensity A))
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal)
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1))) z).toReal) ≤
      criticalPostRootTailMass (n + 1) T /
        scalarEquation49K (n + 1 : ℕ) ((1 : ℝ) / 2) := by
  calc
    _ ≤ physicalDensityTV scalarPhysicalReferenceMeasure
        (scalarPhysicalPosteriorDensity (n + 1 : ℕ) ((1 : ℝ) / 2))
        (r7SelectedRootPhysicalCandidateDensity (n + 1 : ℕ) ((1 : ℝ) / 2)
          T (n + 1)) :=
      escapeDensityTV_le_physicalDensityTV
        ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
        (criticalManuscriptEscapeScale (T (n + 1))) T (n + 1)
        (criticalManuscriptEscapeScale_pos_succ T hT_nonneg hroot n)
        (critical_root_raw_head_mass_pos_succ
          ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot n)
    _ = _ :=
      physicalDensityTV_scalarPhysicalPosterior_candidate_eq_criticalPostRootTail_div_K_succ
        T hT_nonneg hroot n

/-- At the exact moving manuscript escape scale, the literal escape-density
half-`L¹` error tends to zero along critical selected-root successors.  This
uses the proved physical-coordinate endpoint and does not freeze the
coordinate scale. -/
theorem tendsto_escapeDensityTV_criticalManuscriptScale_succ_zero
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      let A := criticalManuscriptEscapeScale (T (n + 1))
      physicalDensityTV
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal)
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1))) z).toReal))
      atTop (𝓝 0) := by
  let F : ℕ → ℝ := fun n =>
    let A := criticalManuscriptEscapeScale (T (n + 1))
    physicalDensityTV
      (escapePositiveReference.withDensity (escapeSquareLogDensity A))
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal)
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1))) z).toReal)
  let G : ℕ → ℝ := fun n =>
    physicalDensityTV scalarPhysicalReferenceMeasure
      (scalarPhysicalPosteriorDensity (n + 1 : ℕ) ((1 : ℝ) / 2))
      (r7SelectedRootPhysicalCandidateDensity (n + 1 : ℕ) ((1 : ℝ) / 2)
        T (n + 1))
  have hG : Tendsto G atTop (𝓝 0) := by
    exact
      VPSP.R7PhysicalCoordinateL1CriticalEndpoint20260923.tendsto_physicalDensityTV_scalarPhysicalPosterior_candidate_critical_succ_zero
        T hT_nonneg hroot
  have hnonneg : ∀ n, 0 ≤ F n := by
    intro n
    unfold F physicalDensityTV
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)
  have hle : ∀ n, F n ≤ G n := by
    intro n
    exact escapeDensityTV_le_physicalDensityTV
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
      (criticalManuscriptEscapeScale (T (n + 1))) T (n + 1)
      (criticalManuscriptEscapeScale_pos_succ T hT_nonneg hroot n)
      (VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_succ
          ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot n)
  exact squeeze_zero hnonneg hle hG

/-- Fully instantiated moving-scale escape-density convergence for the
canonical exact critical-root sequence.  No external root or nonnegativity
premise remains. -/
theorem tendsto_escapeDensityTV_selectedCriticalRoots_succ_zero :
    Tendsto (fun n : ℕ =>
      let A := criticalManuscriptEscapeScale (criticalRootSequence (n + 1))
      physicalDensityTV
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal)
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal
            (Q (n + 1 : ℕ) ((1 : ℝ) / 2) criticalRootSequence (n + 1))) z).toReal))
      atTop (𝓝 0) := by
  exact tendsto_escapeDensityTV_criticalManuscriptScale_succ_zero
    criticalRootSequence criticalRootSequence_nonneg criticalRootSequence_spec

end
end VPSP.R7PhysicalEscapeL1Interface20260924

#print axioms VPSP.R7PhysicalEscapeL1Interface20260924.escapeDensityTV_le_physicalDensityTV
#print axioms VPSP.R7PhysicalEscapeL1Interface20260924.escapeDensityTV_criticalManuscriptScale_succ_le_tail_div_K
#print axioms VPSP.R7PhysicalEscapeL1Interface20260924.tendsto_escapeDensityTV_criticalManuscriptScale_succ_zero
#print axioms VPSP.R7PhysicalEscapeL1Interface20260924.tendsto_escapeDensityTV_selectedCriticalRoots_succ_zero
