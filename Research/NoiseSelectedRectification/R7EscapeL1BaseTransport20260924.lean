import Research.NoiseSelectedRectification.R7NormalMarginalToReal20260924

/-!
# R7 escape-coordinate base-reference real `L¹` transport

The checked square/sign-to-escape CoV and its a.e. inverse preserve the real
`L¹` discrepancy of any two measurable base densities.  The sole exceptional
source fibre remains null.  This is a base-reference theorem; its R7 D/Q
instantiation is stated separately from conventional TV terminology.
-/
namespace VPSP.R7EscapeL1BaseTransport20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7TaggedLocalEscapeCOV20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7AEInverseFactor20260924
open VPSP.R7EscapeWeightedBaseTransport20260924
open VPSP.R7NormalMarginalToReal20260924
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
noncomputable section

/-- The global base CoV transports real integrals of any measurable escape
observable back to the square/sign reference. -/
theorem integral_escapeReference_eq_integral_comp_escapeBase
    (A : ℝ) (hA : 0 < A) (f : EscapeSign × ℝ → ℝ)
    (hf : AEStronglyMeasurable f
      (escapePositiveReference.withDensity (escapeSquareLogDensity A))) :
    (∫ z, f z ∂(escapePositiveReference.withDensity (escapeSquareLogDensity A))) =
      ∫ b, f (escapeBaseMap A b) ∂r7TaggedSquareSignReference := by
  rw [← global A hA]
  apply integral_map (measurable_escapeBaseMap A).aemeasurable
  rw [global A hA]
  exact hf

/-- The a.e. inverse densities preserve the full real `L¹` discrepancy under
 the checked base escape coordinate. -/
theorem integral_norm_escapeInverseDensity_sub_eq
    (A : ℝ) (hA : 0 < A) (w v : (ℝ × ℝ) → ENNReal)
    (hw : Measurable w) (hv : Measurable v) :
    (∫ z, ‖(escapeInverseDensity A w z).toReal -
      (escapeInverseDensity A v z).toReal‖
      ∂(escapePositiveReference.withDensity (escapeSquareLogDensity A))) =
    ∫ b, ‖(w b).toReal - (v b).toReal‖ ∂r7TaggedSquareSignReference := by
  let f : EscapeSign × ℝ → ℝ := fun z =>
    ‖(escapeInverseDensity A w z).toReal - (escapeInverseDensity A v z).toReal‖
  have hf : AEStronglyMeasurable f
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)) :=
    ((measurable_escapeInverseDensity A hw).ennreal_toReal.sub
      (measurable_escapeInverseDensity A hv).ennreal_toReal).norm.aestronglyMeasurable
  rw [show (∫ z, ‖(escapeInverseDensity A w z).toReal -
      (escapeInverseDensity A v z).toReal‖
      ∂(escapePositiveReference.withDensity (escapeSquareLogDensity A))) =
      ∫ z, f z ∂(escapePositiveReference.withDensity (escapeSquareLogDensity A)) by rfl,
    integral_escapeReference_eq_integral_comp_escapeBase A hA f hf]
  have hw' := (aeFactorsThroughEscape_of_measurable A hA w hw).source_ae
  have hv' := (aeFactorsThroughEscape_of_measurable A hA v hv).source_ae
  apply integral_congr_ae
  filter_upwards [hw', hv'] with b hbw hbv
  dsimp [f]
  have hbw' : w b = escapeInverseDensity A w (escapeBaseMap A b) := by
    simpa [aeFactorsThroughEscape_of_measurable] using hbw
  have hbv' : v b = escapeInverseDensity A v (escapeBaseMap A b) := by
    simpa [aeFactorsThroughEscape_of_measurable] using hbv
  rw [← hbw', ← hbv']

/-- The actual R7 D/Q escape inverse densities contract the full tagged
coordinate real `L¹` discrepancy.  All references and normalizations are
literal; this is still not conventional setwise TV. -/
theorem integral_norm_escapeInverseDensity_D_sub_Q_toReal_le
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hA : 0 < A) (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    (∫ z, ‖(escapeInverseDensity A (taggedNormalMarginal (D L beta)) z).toReal -
      (escapeInverseDensity A (taggedNormalMarginal (Q L beta T n)) z).toReal‖
      ∂(escapePositiveReference.withDensity (escapeSquareLogDensity A))) ≤
    ∫ a, ‖(D L beta a).toReal - (Q L beta T n a).toReal‖
      ∂VPSP.R7TaggedTargetCommonReference20260923.r7TaggedTargetReference := by
  rw [integral_norm_escapeInverseDensity_sub_eq A hA
    (taggedNormalMarginal (D L beta)) (taggedNormalMarginal (Q L beta T n))
    (measurable_taggedNormalMarginal _ (measD L beta))
    (measurable_taggedNormalMarginal _ (measurable_Q L beta T n))]
  exact integral_norm_taggedNormalMarginal_D_sub_Q_toReal_le L beta T n hhead

end
end VPSP.R7EscapeL1BaseTransport20260924

#print axioms VPSP.R7EscapeL1BaseTransport20260924.integral_escapeReference_eq_integral_comp_escapeBase
#print axioms VPSP.R7EscapeL1BaseTransport20260924.integral_norm_escapeInverseDensity_sub_eq
#print axioms VPSP.R7EscapeL1BaseTransport20260924.integral_norm_escapeInverseDensity_D_sub_Q_toReal_le

namespace VPSP.R7EscapeL1BaseTransport20260924
open MeasureTheory Set Filter Topology
open scoped ENNReal
open VPSP.R7EscapeNormalMarginalFubini20260924 VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7GlobalLogEscapeCOV20260924 VPSP.R7AEInverseFactor20260924
open VPSP.R7SelectedRootTaggedCandidateDensity20260923 VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
open VPSP.R7TaggedNaturalReferenceL1Partition20260923
open VPSP.R7SelectedRootCriticalPositivity20260923
open VPSP.R7LogTailScalarPhaseRootAtoms

/-- Along the checked positive critical-root successors, the named R7 escape
inverse-density discrepancy tends to zero.  This is density `L¹` on the
explicit escape reference, not a conventional setwise-TV assertion. -/
theorem tendsto_integral_norm_escapeInverseDensity_D_sub_Q_critical_succ_zero
    (A : ℝ) (hA : 0 < A) (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      ∫ z, ‖(escapeInverseDensity A
        (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal -
        (escapeInverseDensity A
          (taggedNormalMarginal (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1))) z).toReal‖
        ∂(escapePositiveReference.withDensity (escapeSquareLogDensity A)))
      atTop (𝓝 0) := by
  let F : ℕ → ℝ := fun n =>
    ∫ z, ‖(escapeInverseDensity A
      (taggedNormalMarginal (D (n + 1 : ℕ) ((1 : ℝ) / 2))) z).toReal -
      (escapeInverseDensity A
        (taggedNormalMarginal (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1))) z).toReal‖
      ∂(escapePositiveReference.withDensity (escapeSquareLogDensity A))
  let G : ℕ → ℝ := fun n =>
    ∫ a, ‖(D (n + 1 : ℕ) ((1 : ℝ) / 2) a).toReal -
      (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1) a).toReal‖
      ∂VPSP.R7TaggedTargetCommonReference20260923.r7TaggedTargetReference
  have htv := tendsto_physicalDensityTV_tagged_D_Q_critical_succ_zero T hT_nonneg hroot
  have hG : Tendsto G atTop (𝓝 0) := by
    have hmul := htv.const_mul (2 : ℝ)
    convert hmul using 1
    · funext n
      unfold G VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923.physicalDensityTV
      ring
    · norm_num
  have hnonneg : ∀ n, 0 ≤ F n := by
    intro n
    exact integral_nonneg fun _ => norm_nonneg _
  have hle : ∀ n, F n ≤ G n := by
    intro n
    exact integral_norm_escapeInverseDensity_D_sub_Q_toReal_le
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) A T (n + 1) hA
      (critical_root_raw_head_mass_pos_succ ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
        T hT_nonneg hroot n)
  exact squeeze_zero hnonneg hle hG

end VPSP.R7EscapeL1BaseTransport20260924

#print axioms VPSP.R7EscapeL1BaseTransport20260924.tendsto_integral_norm_escapeInverseDensity_D_sub_Q_critical_succ_zero
