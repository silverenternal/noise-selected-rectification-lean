import Mathlib
import Research.NoiseSelectedRectification.R4DensitySignedVariationBridge20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedProbabilityDensityCertificates20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedDensityTVBound20260924

/-!
# Conventional setwise total variation for common real densities

This file closes the measure-theoretic bridge without appealing to a missing
Jordan-variation API.  For two nonnegative integrable densities with equal
mass, it proves directly that half their `L¹` distance is the greatest
absolute discrepancy over measurable events.  A separate theorem identifies
each event discrepancy with the corresponding positive `withDensity`
measures.
-/

namespace VPSP.R4ConventionalSetwiseTVBridge20260924

noncomputable section

open MeasureTheory
open VPSP.R4DensityHalfL1TV20260924
open VPSP.R4DensitySignedVariationBridge20260924
open VPSP.R4BranchAdaptedProbabilityDensityCertificates20260924
open VPSP.R4BranchAdaptedDensityTVBound20260924
open VPSP.R4AllSeparationUniformRatio20260924
open VPSP.R4PositiveSeparationUniformRatio20260924
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchSelectedWeightIntegrability20260924
open VPSP.R4BranchSelectedWeightInterface20260924

/-- Absolute discrepancies obtained by integrating `p-q` over measurable
events. -/
def densityEventDiscrepancies {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p q : X → ℝ) : Set ℝ :=
  {d | ∃ s : Set X, MeasurableSet s ∧ d = |∫ x in s, p x - q x ∂μ|}

/-- Conventional absolute discrepancies of two finite measures over
measurable events, expressed through `Measure.real`. -/
def measureEventDiscrepancies {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : Set ℝ :=
  {d | ∃ s : Set X, MeasurableSet s ∧ d = |μ.real s - ν.real s|}

/-- The literal algebraic R4 kernel is Borel measurable. -/
theorem measurable_h (m n : ℕ) (L : ℝ) : Measurable (h m n L) := by
  unfold h
  fun_prop

/-- The normalized raw R4 expression is Borel measurable whenever the prior
is Borel measurable. -/
theorem measurable_normalizedRawDensity
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L : ℝ} (hρ : Measurable ρ) :
    Measurable (fun y : ℝ => (ρ (δ * y) * h m n L y) /
      (∫ z : ℝ, ρ (δ * z) * h m n L z)) := by
  exact ((hρ.comp (measurable_const.mul measurable_id)).mul
    (measurable_h m n L)).div_const _

/-- The normalized selected-contact R4 expression is Borel measurable; the
selector has only two fixed contact values. -/
theorem measurable_normalizedSelectedDensity
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L : ℝ} :
    Measurable (fun y : ℝ => (nearestContactWeight ρ δ L y * h m n L y) /
      (∫ z : ℝ, nearestContactWeight ρ δ L z * h m n L z)) := by
  have hw : Measurable (fun y : ℝ => nearestContactWeight ρ δ L y) := by
    simpa only [← selectedContactWeight_eq_nearestContactWeight] using
      measurable_selectedContactWeight ρ δ L
  exact (hw.mul (measurable_h m n L)).div_const _

/-- If an integrable real function has integral zero, every event integral is
bounded by half its `L¹` norm. -/
theorem abs_setIntegral_le_half_integral_abs
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) (hzero : ∫ x, f x ∂μ = 0)
    {s : Set X} (hs : MeasurableSet s) :
    |∫ x in s, f x ∂μ| ≤ (1 / 2 : ℝ) * ∫ x, |f x| ∂μ := by
  have hs_le : |∫ x in s, f x ∂μ| ≤ ∫ x in s, |f x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le
      (hf.norm.restrict) (ae_restrict_of_forall_mem hs fun x _ => le_rfl)
  have hc_le : |∫ x in s, f x ∂μ| ≤ ∫ x in sᶜ, |f x| ∂μ := by
    have hcomp : ∫ x in sᶜ, f x ∂μ = -(∫ x in s, f x ∂μ) := by
      have hadd := integral_add_compl hs hf
      linarith
    rw [← abs_neg (∫ x in s, f x ∂μ), ← hcomp]
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le
      (hf.norm.restrict) (ae_restrict_of_forall_mem hs.compl fun x _ => le_rfl)
  have habs_split := integral_add_compl hs hf.abs
  linarith

/-- The positive set of a measurable integrable zero-mass function attains
half of its `L¹` norm. -/
theorem exists_measurableSet_abs_setIntegral_eq_half_integral_abs
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hfm : Measurable f) (hf : Integrable f μ)
    (hzero : ∫ x, f x ∂μ = 0) :
    ∃ s : Set X, MeasurableSet s ∧
      |∫ x in s, f x ∂μ| = (1 / 2 : ℝ) * ∫ x, |f x| ∂μ := by
  let s : Set X := {x | 0 ≤ f x}
  have hs : MeasurableSet s := measurableSet_le measurable_const hfm
  refine ⟨s, hs, ?_⟩
  have hpos : ∫ x in s, f x ∂μ = ∫ x, (f x)⁺ ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    exact ae_of_all μ fun x => by
      by_cases hx : x ∈ s
      · have hx' : 0 ≤ f x := hx
        simp [hx, PosPart.posPart, max_eq_left hx']
      · have hneg : f x < 0 := lt_of_not_ge hx
        simp [hx, PosPart.posPart, max_eq_right hneg.le]
  rw [hpos, abs_of_nonneg (integral_nonneg fun x => by positivity)]
  have habs := integral_abs_eq_two_mul_integral_posPart_sub_integral hf
  rw [hzero, sub_zero] at habs
  linarith

/-- Half `L¹` is exactly the greatest measurable-event discrepancy for two
measurable integrable functions of equal total mass. -/
theorem half_l1_isGreatest_densityEventDiscrepancies
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p q : X → ℝ)
    (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hmass : (∫ x, p x ∂μ) = ∫ x, q x ∂μ) :
    IsGreatest (densityEventDiscrepancies μ p q)
      ((1 / 2 : ℝ) * ∫ x, |p x - q x| ∂μ) := by
  have hdiff : Integrable (p - q) μ := hp.sub hq
  have hzero : ∫ x, p x - q x ∂μ = 0 := by
    rw [integral_sub hp hq]
    exact sub_eq_zero.mpr hmass
  obtain ⟨s, hs, hattain⟩ :=
    exists_measurableSet_abs_setIntegral_eq_half_integral_abs
      (hpm.sub hqm) hdiff hzero
  refine ⟨⟨s, hs, ?_⟩, ?_⟩
  · simpa only [Pi.sub_apply] using hattain.symm
  · intro d hd
    obtain ⟨t, ht, rfl⟩ := hd
    exact abs_setIntegral_le_half_integral_abs hdiff hzero ht

/-- Consequently the real supremum of measurable-event discrepancies is
half `L¹`. -/
theorem csSup_densityEventDiscrepancies_eq_half_l1
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p q : X → ℝ)
    (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hmass : (∫ x, p x ∂μ) = ∫ x, q x ∂μ) :
    sSup (densityEventDiscrepancies μ p q) =
      (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂μ :=
  (half_l1_isGreatest_densityEventDiscrepancies μ p q hpm hqm hp hq hmass).csSup_eq

/-- On each measurable event, the difference of the two positive R4 density
measures is the integral of the density difference. -/
theorem r4DensityMeasure_real_sub_eq_setIntegral
    {p q : ℝ → ℝ} (hp : Integrable p volume) (hq : Integrable q volume)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (r4DensityMeasure p).real s - (r4DensityMeasure q).real s =
      ∫ x in s, p x - q x := by
  letI : IsFiniteMeasure (r4DensityMeasure p) :=
    isFiniteMeasure_withDensity_ofReal hp.hasFiniteIntegral
  letI : IsFiniteMeasure (r4DensityMeasure q) :=
    isFiniteMeasure_withDensity_ofReal hq.hasFiniteIntegral
  have hsigned := r4DensityMeasure_signed_sub_eq hp hq hp_nonneg hq_nonneg
  have happ := congrArg (fun σ : SignedMeasure ℝ => σ s) hsigned
  simpa only [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable hs,
    VPSP.R7FixedReferenceSignedVariationBridge20260924.realDensitySignedDifference,
    MeasureTheory.withDensityᵥ_apply (hp.sub hq) hs, Pi.sub_apply] using happ

/-- The measure-level event discrepancies are exactly the density-level event
discrepancies. -/
theorem measureEventDiscrepancies_r4DensityMeasure_eq
    {p q : ℝ → ℝ} (hp : Integrable p volume) (hq : Integrable q volume)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x) :
    measureEventDiscrepancies (r4DensityMeasure p) (r4DensityMeasure q) =
      densityEventDiscrepancies volume p q := by
  ext d
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by rw [r4DensityMeasure_real_sub_eq_setIntegral hp hq
      hp_nonneg hq_nonneg hs]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by rw [r4DensityMeasure_real_sub_eq_setIntegral hp hq
      hp_nonneg hq_nonneg hs]⟩

/-- For nonnegative probability densities on Lebesgue measure, the
conventional supremum over measurable events is exactly the R4 half-`L¹`
functional. -/
theorem csSup_measureEventDiscrepancies_r4DensityMeasure_eq_r4DensityTV
    {p q : ℝ → ℝ} (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p volume) (hq : Integrable q volume)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_mass : (∫ x, p x) = 1) (hq_mass : (∫ x, q x) = 1) :
    sSup (measureEventDiscrepancies (r4DensityMeasure p) (r4DensityMeasure q)) =
      r4DensityTV p q := by
  rw [measureEventDiscrepancies_r4DensityMeasure_eq hp hq hp_nonneg hq_nonneg]
  rw [csSup_densityEventDiscrepancies_eq_half_l1 volume p q hpm hqm hp hq
    (hp_mass.trans hq_mass.symm)]
  rfl

/-- The probability-density certificate is precisely enough for the
nonnegativity, integrability, and equal-mass inputs; measurability is kept
explicit because the current certificate records only integrability. -/
theorem csSup_measureEventDiscrepancies_eq_r4DensityTV_of_certificates
    {p q : ℝ → ℝ} (hpm : Measurable p) (hqm : Measurable q)
    (hp : LebesgueProbabilityDensityCertificate p)
    (hq : LebesgueProbabilityDensityCertificate q) :
    sSup (measureEventDiscrepancies (r4DensityMeasure p) (r4DensityMeasure q)) =
      r4DensityTV p q :=
  csSup_measureEventDiscrepancies_r4DensityMeasure_eq_r4DensityTV
    hpm hqm hp.integrable hq.integrable hp.nonneg hq.nonneg
    hp.integral_eq_one hq.integral_eq_one

/-- Any established half-`L¹` bound therefore transfers verbatim to the
conventional supremum-over-events distance. -/
theorem csSup_measureEventDiscrepancies_le_of_r4DensityTV_le
    {p q : ℝ → ℝ} (hpm : Measurable p) (hqm : Measurable q)
    (hp : LebesgueProbabilityDensityCertificate p)
    (hq : LebesgueProbabilityDensityCertificate q) {B : ℝ}
    (hB : r4DensityTV p q ≤ B) :
    sSup (measureEventDiscrepancies (r4DensityMeasure p) (r4DensityMeasure q)) ≤ B := by
  rw [csSup_measureEventDiscrepancies_eq_r4DensityTV_of_certificates hpm hqm hp hq]
  exact hB

/-- The literal R4 display-(14) densities, now under the manuscript's global
prior nonnegativity premise, satisfy the conventional supremum-over-events
total-variation bound.  The measures, normalizers, kernels, and separation
parameter are exactly those used by the existing density half-`L¹` theorem. -/
theorem r4_conventional_setwiseTV_le_selected_theta
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ M : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hρ : Measurable ρ)
    (hρnonneg : ∀ x : ℝ, 0 ≤ ρ x) (hbound : ∀ x : ℝ, ‖ρ x‖ ≤ M)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hδ : 0 ≤ δ) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L)
    (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α))
    (hmargin : 2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
      (largePositiveUniformConstant m n α) / ρ 0 < 1) :
    let p := fun y : ℝ => (ρ (δ * y) * h m n L y) /
      (∫ z : ℝ, ρ (δ * z) * h m n L z)
    let q := fun y : ℝ => (nearestContactWeight ρ δ L y * h m n L y) /
      (∫ z : ℝ, nearestContactWeight ρ δ L z * h m n L z)
    sSup (measureEventDiscrepancies (r4DensityMeasure p) (r4DensityMeasure q)) ≤
      (2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
        (largePositiveUniformConstant m n α) / ρ 0) /
        (1 - (2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
          (largePositiveUniformConstant m n α) / ρ 0)) := by
  dsimp only
  have hp := rawProbabilityDensityCertificate hm hn hρ hρnonneg hbound hholder
    hA hα hδ hρ0 hτeq hτsmall hmargin
  have hq := selectedProbabilityDensityCertificate hm hn hρnonneg hholder hA hα
    hρ0 hτeq hτsmall
  apply csSup_measureEventDiscrepancies_le_of_r4DensityTV_le
    (measurable_normalizedRawDensity hρ) measurable_normalizedSelectedDensity hp hq
  exact r4DensityTV_le_selected_theta hm hn hρ hbound hholder hA hα hδ hρ0
    hτeq hτsmall hmargin

#print axioms abs_setIntegral_le_half_integral_abs
#print axioms measurable_h
#print axioms measurable_normalizedRawDensity
#print axioms measurable_normalizedSelectedDensity
#print axioms exists_measurableSet_abs_setIntegral_eq_half_integral_abs
#print axioms half_l1_isGreatest_densityEventDiscrepancies
#print axioms csSup_densityEventDiscrepancies_eq_half_l1
#print axioms r4DensityMeasure_real_sub_eq_setIntegral
#print axioms measureEventDiscrepancies_r4DensityMeasure_eq
#print axioms csSup_measureEventDiscrepancies_r4DensityMeasure_eq_r4DensityTV
#print axioms csSup_measureEventDiscrepancies_eq_r4DensityTV_of_certificates
#print axioms csSup_measureEventDiscrepancies_le_of_r4DensityTV_le
#print axioms r4_conventional_setwiseTV_le_selected_theta

end

end VPSP.R4ConventionalSetwiseTVBridge20260924
