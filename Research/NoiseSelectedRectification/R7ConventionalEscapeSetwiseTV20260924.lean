import Mathlib
import Research.NoiseSelectedRectification.R4ConventionalSetwiseTVBridge20260924
import Research.NoiseSelectedRectification.R7PhysicalEscapeProbabilityCertificates20260924
import Research.NoiseSelectedRectification.R7PhysicalEscapeL1Interface20260924
import Research.NoiseSelectedRectification.R7CriticalRootSelection20260924

/-!
# Conventional setwise TV for the literal R7 escape densities

This module extracts the arbitrary-reference part of the direct measurable-
event supremum argument and applies it to the two exact real densities in the
R7 physical escape `L¹` interface.  Their probability certificates supply
all nonnegativity, integrability, and equal-mass premises.
-/

namespace VPSP.R7ConventionalEscapeSetwiseTV20260924

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.R4ConventionalSetwiseTVBridge20260924
open VPSP.R7FixedReferenceSignedVariationBridge20260924
open VPSP.R7PhysicalEscapeProbabilityCertificates20260924
open VPSP.R7PhysicalEscapeL1Interface20260924
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7AEInverseFactor20260924
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootCommonReferenceDensity20260923
open VPSP.R7SelectedRootDensityPartition20260923
open VPSP.R7SelectedRootCriticalPositivity20260923
open VPSP.R7CriticalManuscriptCutoffAlignment20260924
open VPSP.R7CriticalLogTailEndpointComposition20260923
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalRootSelection20260924
open VPSP.R7CriticalRootSelection20260924

noncomputable section

/-- On every measurable event, positive real-density measures over an
arbitrary common reference differ by the set integral of their density
difference. -/
theorem realDensityMeasure_real_sub_eq_setIntegral
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    {s : Set X} (hs : MeasurableSet s) :
    (realDensityMeasure μ p).real s - (realDensityMeasure μ q).real s =
      ∫ x in s, p x - q x ∂μ := by
  letI : IsFiniteMeasure (realDensityMeasure μ p) :=
    isFiniteMeasure_withDensity_ofReal hp.hasFiniteIntegral
  letI : IsFiniteMeasure (realDensityMeasure μ q) :=
    isFiniteMeasure_withDensity_ofReal hq.hasFiniteIntegral
  have hsigned := realDensityMeasure_signed_sub_eq μ p q hp hq hp_nonneg hq_nonneg
  have happ := congrArg (fun σ : SignedMeasure X => σ s) hsigned
  simpa only [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable hs,
    realDensitySignedDifference, MeasureTheory.withDensityᵥ_apply (hp.sub hq) hs,
    Pi.sub_apply] using happ

/-- Measure-event discrepancies and density-event discrepancies coincide for
two nonnegative integrable real densities over any common reference. -/
theorem measureEventDiscrepancies_realDensityMeasure_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x) :
    measureEventDiscrepancies (realDensityMeasure μ p) (realDensityMeasure μ q) =
      densityEventDiscrepancies μ p q := by
  ext d
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by rw [realDensityMeasure_real_sub_eq_setIntegral hp hq
      hp_nonneg hq_nonneg hs]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by rw [realDensityMeasure_real_sub_eq_setIntegral hp hq
      hp_nonneg hq_nonneg hs]⟩

/-- Relative probability-density certificates identify the conventional
measurable-event supremum with the fixed-reference half-`L¹` functional. -/
theorem csSup_measureEventDiscrepancies_eq_physicalDensityTV_of_certificates
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p q : X → ℝ)
    (hpm : Measurable p) (hqm : Measurable q)
    (hp : ReferenceProbabilityDensityCertificate μ p)
    (hq : ReferenceProbabilityDensityCertificate μ q) :
    sSup (measureEventDiscrepancies
      (realDensityMeasure μ p) (realDensityMeasure μ q)) =
      physicalDensityTV μ p q := by
  rw [measureEventDiscrepancies_realDensityMeasure_eq hp.integrable hq.integrable
    hp.nonneg hq.nonneg]
  simpa only [physicalDensityTV, Real.norm_eq_abs] using
    csSup_densityEventDiscrepancies_eq_half_l1 μ p q hpm hqm
      hp.integrable hq.integrable (hp.integral_eq_one.trans hq.integral_eq_one.symm)

/-- The conventional event-supremum TV of the two literal R7 escape density
measures is exactly the half-`L¹` quantity already used by the physical escape
interface. -/
theorem escapeSetwiseTV_eq_escapeDensityTV
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hA : 0 < A) (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    sSup (measureEventDiscrepancies
      (realDensityMeasure
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (D L beta)) z).toReal))
      (realDensityMeasure
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (Q L beta T n)) z).toReal))) =
    physicalDensityTV
      (escapePositiveReference.withDensity (escapeSquareLogDensity A))
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal (D L beta)) z).toReal)
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal (Q L beta T n)) z).toReal) := by
  apply csSup_measureEventDiscrepancies_eq_physicalDensityTV_of_certificates
  · exact (measurable_escapeInverseDensity A
      (measurable_taggedNormalMarginal _ (measD L beta))).ennreal_toReal
  · exact (measurable_escapeInverseDensity A
      (measurable_taggedNormalMarginal _ (measurable_Q L beta T n))).ennreal_toReal
  · exact fullEscapeRealDensityCertificate L beta A hA
  · exact selectedEscapeRealDensityCertificate L beta A T n hA hhead

/-- The direct physical-to-escape contraction is therefore a conventional
setwise-TV contraction for the two exact escape probability measures. -/
theorem escapeSetwiseTV_le_physicalDensityTV
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hA : 0 < A) (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    sSup (measureEventDiscrepancies
      (realDensityMeasure
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (D L beta)) z).toReal))
      (realDensityMeasure
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (Q L beta T n)) z).toReal))) ≤
    physicalDensityTV scalarPhysicalReferenceMeasure
      (scalarPhysicalPosteriorDensity L beta)
      (r7SelectedRootPhysicalCandidateDensity L beta T n) := by
  rw [escapeSetwiseTV_eq_escapeDensityTV L beta A T n hA hhead]
  exact escapeDensityTV_le_physicalDensityTV L beta A T n hA hhead

/-- At each critical successor and the exact moving manuscript scale, the
conventional escape-coordinate setwise TV is bounded by the equation-(49)
post-root tail divided by its physical normalizer. -/
theorem escapeSetwiseTV_criticalManuscriptScale_succ_le_tail_div_K
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (n : ℕ) :
    let A := criticalManuscriptEscapeScale (T (n + 1))
    sSup (measureEventDiscrepancies
      (realDensityMeasure
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal))
      (realDensityMeasure
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1))) z).toReal))) ≤
      criticalPostRootTailMass (n + 1) T /
        scalarEquation49K (n + 1 : ℕ) ((1 : ℝ) / 2) := by
  dsimp only
  rw [escapeSetwiseTV_eq_escapeDensityTV
    ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
    (criticalManuscriptEscapeScale (T (n + 1))) T (n + 1)
    (criticalManuscriptEscapeScale_pos_succ T hT_nonneg hroot n)
    (critical_root_raw_head_mass_pos_succ
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot n)]
  exact escapeDensityTV_criticalManuscriptScale_succ_le_tail_div_K
    T hT_nonneg hroot n

/-- At the exact moving manuscript scale, the conventional event-supremum TV
of the two literal escape probability measures tends to zero along critical
successors. -/
theorem tendsto_escapeSetwiseTV_criticalManuscriptScale_succ_zero
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      let A := criticalManuscriptEscapeScale (T (n + 1))
      sSup (measureEventDiscrepancies
        (realDensityMeasure
          (escapePositiveReference.withDensity (escapeSquareLogDensity A))
          (fun z => (escapeInverseDensity A
            (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal))
        (realDensityMeasure
          (escapePositiveReference.withDensity (escapeSquareLogDensity A))
          (fun z => (escapeInverseDensity A
            (taggedNormalMarginal
              (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1))) z).toReal))))
      atTop (𝓝 0) := by
  let F : ℕ → ℝ := fun n =>
    let A := criticalManuscriptEscapeScale (T (n + 1))
    sSup (measureEventDiscrepancies
      (realDensityMeasure
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal))
      (realDensityMeasure
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal
            (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1))) z).toReal)))
  let G : ℕ → ℝ := fun n =>
    let A := criticalManuscriptEscapeScale (T (n + 1))
    physicalDensityTV
      (escapePositiveReference.withDensity (escapeSquareLogDensity A))
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal)
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal
          (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1))) z).toReal)
  have hFG : F = G := by
    funext n
    exact escapeSetwiseTV_eq_escapeDensityTV
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
      (criticalManuscriptEscapeScale (T (n + 1))) T (n + 1)
      (criticalManuscriptEscapeScale_pos_succ T hT_nonneg hroot n)
      (critical_root_raw_head_mass_pos_succ
        ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot n)
  change Tendsto F atTop (𝓝 0)
  rw [hFG]
  exact tendsto_escapeDensityTV_criticalManuscriptScale_succ_zero
    T hT_nonneg hroot

/-- Fully instantiated conventional escape-coordinate TV convergence for the
canonical critical-root sequence. -/
theorem tendsto_escapeSetwiseTV_selectedCriticalRoots_succ_zero :
    Tendsto (fun n : ℕ =>
      let A := criticalManuscriptEscapeScale (criticalRootSequence (n + 1))
      sSup (measureEventDiscrepancies
        (realDensityMeasure
          (escapePositiveReference.withDensity (escapeSquareLogDensity A))
          (fun z => (escapeInverseDensity A
            (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal))
        (realDensityMeasure
          (escapePositiveReference.withDensity (escapeSquareLogDensity A))
          (fun z => (escapeInverseDensity A
            (taggedNormalMarginal
              (Q (n + 1 : ℕ) ((1 : ℝ) / 2) criticalRootSequence
                (n + 1))) z).toReal))))
      atTop (𝓝 0) := by
  exact tendsto_escapeSetwiseTV_criticalManuscriptScale_succ_zero
    criticalRootSequence criticalRootSequence_nonneg criticalRootSequence_spec

#print axioms realDensityMeasure_real_sub_eq_setIntegral
#print axioms measureEventDiscrepancies_realDensityMeasure_eq
#print axioms csSup_measureEventDiscrepancies_eq_physicalDensityTV_of_certificates
#print axioms escapeSetwiseTV_eq_escapeDensityTV
#print axioms escapeSetwiseTV_le_physicalDensityTV
#print axioms escapeSetwiseTV_criticalManuscriptScale_succ_le_tail_div_K
#print axioms tendsto_escapeSetwiseTV_criticalManuscriptScale_succ_zero
#print axioms tendsto_escapeSetwiseTV_selectedCriticalRoots_succ_zero

end

end VPSP.R7ConventionalEscapeSetwiseTV20260924
