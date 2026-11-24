import Research.NoiseSelectedRectification.R7NormalMarginalL1Contraction20260924
import Research.NoiseSelectedRectification.R7TaggedNaturalReferenceL1Partition20260923

/-!
# R7 normal marginal: ENNReal to real identification

This module identifies the `toReal` of an ENNReal product marginal with the
normal integral of the pointwise real density, almost everywhere.  It supplies
the conversion edge needed to apply the checked real `L¹` marginal
contraction to the actual R7 D/Q densities.  It does not yet transport a base
integral through escape coordinates.
-/
namespace VPSP.R7NormalMarginalToReal20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootTaggedHeadPreimage20260923
open VPSP.R7FullPosteriorCoordinateBridge20260923
open VPSP.R7SelectedRootTaggedRestrictionTransport20260923
open VPSP.R7NormalMarginalL1Contraction20260924
open VPSP.R7TaggedNaturalReferenceL1Partition20260923
noncomputable section

/-- A finite ENNReal product integral makes the real integral commute with
normal marginalization almost everywhere. -/
theorem ae_toReal_lintegral_prod_right_eq_integral_toReal
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (ρ : α × β → ENNReal) (hρ : Measurable ρ)
    (hfin : ∫⁻ z, ρ z ∂μ.prod ν ≠ ⊤) :
    ∀ᵐ x ∂μ, (∫⁻ y, ρ (x, y) ∂ν).toReal = ∫ y, (ρ (x, y)).toReal ∂ν := by
  have hinner_meas : Measurable (fun x => ∫⁻ y, ρ (x, y) ∂ν) := hρ.lintegral_prod_right'
  have hinner_fin : ∫⁻ x, (∫⁻ y, ρ (x, y) ∂ν) ∂μ ≠ ⊤ := by
    rw [← lintegral_prod ρ hρ.aemeasurable]
    exact hfin
  filter_upwards [ae_lt_top hinner_meas hinner_fin] with x hx
  have hfiber_meas : Measurable (fun y => ρ (x, y)) :=
    hρ.comp (measurable_const.prodMk measurable_id)
  have hfiber_ae_fin : ∀ᵐ y ∂ν, ρ (x, y) < ⊤ :=
    ae_lt_top hfiber_meas (ne_of_lt hx)
  exact (integral_toReal hfiber_meas.aemeasurable hfiber_ae_fin).symm

private lemma lintegral_D_ne_top (L beta : ℝ) :
    ∫⁻ a, D L beta a ∂VPSP.R7TaggedTargetCommonReference20260923.r7TaggedTargetReference ≠ ⊤ := by
  rw [← setLIntegral_univ, ← MeasureTheory.withDensity_apply (D L beta) MeasurableSet.univ]
  rw [← VPSP.R7SelectedRootTaggedCandidateDensity20260923.full L beta, r7NormalizedFullTaggedTargetMeasure_univ]
  norm_num

private lemma measurable_Q (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measurable (Q L beta T n) := by
  unfold Q
  exact ((measD L beta).indicator (measurableSet_r7TaggedSelectedRootHead T n)).const_smul _

private lemma lintegral_Q_ne_top (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    ∫⁻ a, Q L beta T n a ∂VPSP.R7TaggedTargetCommonReference20260923.r7TaggedTargetReference ≠ ⊤ := by
  rw [← setLIntegral_univ, ← MeasureTheory.withDensity_apply (Q L beta T n) MeasurableSet.univ]
  rw [← VPSP.R7SelectedRootTaggedCandidateDensity20260923.cand L beta T n hhead]
  rw [Measure.map_apply (measurable_r7PhysicalToTaggedMap L beta) MeasurableSet.univ]
  simp only [Set.preimage_univ]
  rw [r7SelectedRootPhysicalCandidateMeasure_univ L beta T n hhead]
  norm_num

/-- The D escape normal marginal agrees a.e. after `toReal` with the ordinary
real normal integral. -/
theorem ae_taggedNormalMarginal_D_toReal_eq_normalMarginal
    (L beta : ℝ) :
    ∀ᵐ b ∂r7TaggedSquareSignReference,
      (taggedNormalMarginal (D L beta) b).toReal =
        normalMarginal volume (fun z => (D L beta z).toReal) b := by
  have hprod : ∫⁻ z, D L beta z ∂r7TaggedSquareSignReference.prod volume ≠ ⊤ := by
    rw [← r7TaggedTargetReference_eq_squareSign_prod_volume]
    exact lintegral_D_ne_top L beta
  simpa [taggedNormalMarginal, normalMarginal] using
    (ae_toReal_lintegral_prod_right_eq_integral_toReal
      r7TaggedSquareSignReference volume (D L beta) (measD L beta) hprod)

/-- The Q escape normal marginal has the same a.e. real-integral
identification once the literal selected-head mass is positive. -/
theorem ae_taggedNormalMarginal_Q_toReal_eq_normalMarginal
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    ∀ᵐ b ∂r7TaggedSquareSignReference,
      (taggedNormalMarginal (Q L beta T n) b).toReal =
        normalMarginal volume (fun z => (Q L beta T n z).toReal) b := by
  have hprod : ∫⁻ z, Q L beta T n z ∂r7TaggedSquareSignReference.prod volume ≠ ⊤ := by
    rw [← r7TaggedTargetReference_eq_squareSign_prod_volume]
    exact lintegral_Q_ne_top L beta T n hhead
  simpa [taggedNormalMarginal, normalMarginal] using
    (ae_toReal_lintegral_prod_right_eq_integral_toReal
      r7TaggedSquareSignReference volume (Q L beta T n) (measurable_Q L beta T n) hprod)

/-- The actual R7 D/Q normal marginals contract the already checked full
 tagged-coordinate real-density discrepancy.  This remains a base-reference
statement, before the separate escape-coordinate integral transport. -/
theorem integral_norm_taggedNormalMarginal_D_sub_Q_toReal_le
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    (∫ b, ‖(taggedNormalMarginal (D L beta) b).toReal -
      (taggedNormalMarginal (Q L beta T n) b).toReal‖
      ∂r7TaggedSquareSignReference) ≤
    ∫ a, ‖(D L beta a).toReal - (Q L beta T n a).toReal‖
      ∂VPSP.R7TaggedTargetCommonReference20260923.r7TaggedTargetReference := by
  letI : SFinite r7TaggedSquareSignReference := by
    unfold r7TaggedSquareSignReference
    infer_instance
  have hf : Integrable (fun z => (D L beta z).toReal)
      (r7TaggedSquareSignReference.prod volume) := by
    rw [← r7TaggedTargetReference_eq_squareSign_prod_volume]
    exact integrable_D_toReal L beta
  have hg : Integrable (fun z => (Q L beta T n z).toReal)
      (r7TaggedSquareSignReference.prod volume) := by
    rw [← r7TaggedTargetReference_eq_squareSign_prod_volume]
    exact integrable_Q_toReal L beta T n hhead
  have hbase := integral_norm_normalMarginal_sub_le
    r7TaggedSquareSignReference volume
    (fun z => (D L beta z).toReal) (fun z => (Q L beta T n z).toReal) hf hg
  have hD := ae_taggedNormalMarginal_D_toReal_eq_normalMarginal L beta
  have hQ := ae_taggedNormalMarginal_Q_toReal_eq_normalMarginal L beta T n hhead
  calc
    (∫ b, ‖(taggedNormalMarginal (D L beta) b).toReal -
        (taggedNormalMarginal (Q L beta T n) b).toReal‖
        ∂r7TaggedSquareSignReference) =
      ∫ b, ‖normalMarginal volume (fun z => (D L beta z).toReal) b -
        normalMarginal volume (fun z => (Q L beta T n z).toReal) b‖
        ∂r7TaggedSquareSignReference := by
          apply integral_congr_ae
          filter_upwards [hD, hQ] with b hbD hbQ
          rw [hbD, hbQ]
    _ ≤ ∫ z, ‖(D L beta z).toReal - (Q L beta T n z).toReal‖
        ∂r7TaggedSquareSignReference.prod volume := hbase
    _ = ∫ a, ‖(D L beta a).toReal - (Q L beta T n a).toReal‖
        ∂VPSP.R7TaggedTargetCommonReference20260923.r7TaggedTargetReference := by
          rw [r7TaggedTargetReference_eq_squareSign_prod_volume]

end
end VPSP.R7NormalMarginalToReal20260924

#print axioms VPSP.R7NormalMarginalToReal20260924.ae_toReal_lintegral_prod_right_eq_integral_toReal
#print axioms VPSP.R7NormalMarginalToReal20260924.ae_taggedNormalMarginal_D_toReal_eq_normalMarginal
#print axioms VPSP.R7NormalMarginalToReal20260924.ae_taggedNormalMarginal_Q_toReal_eq_normalMarginal
#print axioms VPSP.R7NormalMarginalToReal20260924.integral_norm_taggedNormalMarginal_D_sub_Q_toReal_le
