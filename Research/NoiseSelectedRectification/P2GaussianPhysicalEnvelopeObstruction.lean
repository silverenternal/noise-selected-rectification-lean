import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant

/-!
A normalized quadratic likelihood cannot admit a fixed integrable physical
pointwise envelope near its maximum, even with only rational noise levels.
Blueprint: todo/G1_2_MINEA_MAJORANT_TRANSLATION_BLUEPRINT_20260913.md.
-/
namespace VPSP.P2GaussianPhysicalEnvelopeObstruction
open Set MeasureTheory
open scoped ENNReal

/-- Countable noise parameters make the conull-set intersection legitimate.
This theorem rules out a fixed physical envelope, not cell integral bounds
or envelopes after rescaling the normal variable. -/
theorem no_integrable_rational_noise_majorant
    {b epsilonMax : ℝ} (hb : 0 < b) (he : 0 < epsilonMax)
    (M : ℝ → ℝ) (hM : IntegrableOn M (Ioo 0 b)) :
    ¬ (∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) < epsilonMax →
      ∀ᵐ t ∂volume.restrict (Ioo 0 b),
        Real.exp (-(t ^ 2) / (r : ℝ) ^ 2) / (r : ℝ) ≤ M t) := by
  intro hdom
  let c : ℝ := min b epsilonMax / 2
  have hc : 0 < c := div_pos (lt_min hb he) (by norm_num)
  have hcb : c ≤ b := by dsimp [c]; linarith [min_le_left b epsilonMax]
  have hce : 2 * c ≤ epsilonMax := by dsimp [c]; linarith [min_le_right b epsilonMax]
  have hsub : Ioo 0 c ⊆ Ioo 0 b := fun t ht => ⟨ht.1, ht.2.trans_le hcb⟩
  have hMsmall : IntegrableOn M (Ioo 0 c) := hM.mono_set hsub
  have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 c),
      ∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) < epsilonMax →
        Real.exp (-(t ^ 2) / (r : ℝ) ^ 2) / (r : ℝ) ≤ M t := by
    apply ae_all_iff.mpr
    intro r
    by_cases hr0 : 0 < (r : ℝ)
    · by_cases hre : (r : ℝ) < epsilonMax
      · filter_upwards [(hdom r hr0 hre).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))]
          with t ht using fun _ _ => ht
      · exact Filter.Eventually.of_forall fun _ _ h => False.elim (hre h)
    · exact Filter.Eventually.of_forall fun _ h _ => False.elim (hr0 h)
  have hlower : ∀ᵐ t ∂volume.restrict (Ioo 0 c),
      Real.exp (-1) / 2 * t⁻¹ ≤ M t := by
    filter_upwards [hall, ae_restrict_mem measurableSet_Ioo] with t ht htc
    obtain ⟨r, htr, hrt⟩ := exists_rat_btwn (show t < 2 * t by linarith [htc.1])
    have hr0 : 0 < (r : ℝ) := htc.1.trans htr
    have hre : (r : ℝ) < epsilonMax := hrt.trans_le (by linarith [htc.2])
    have hexp : Real.exp (-1) ≤ Real.exp (-(t ^ 2) / (r : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      apply (le_div_iff₀ (sq_pos_of_pos hr0)).mpr
      nlinarith [sq_nonneg ((r : ℝ) - t)]
    calc
      Real.exp (-1) / 2 * t⁻¹ ≤ Real.exp (-1) / (r : ℝ) := by
        calc
          Real.exp (-1) / 2 * t⁻¹ = Real.exp (-1) / (2 * t) := by ring
          _ ≤ Real.exp (-1) / (r : ℝ) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hr0 hrt.le
      _ ≤ Real.exp (-(t ^ 2) / (r : ℝ) ^ 2) / (r : ℝ) :=
        div_le_div_of_nonneg_right hexp hr0.le
      _ ≤ M t := ht r hr0 hre
  have hinv : IntegrableOn (fun t : ℝ => Real.exp (-1) / 2 * t⁻¹) (Ioo 0 c) := by
    apply hMsmall.mono' (by fun_prop)
    filter_upwards [hlower, ae_restrict_mem measurableSet_Ioo] with t ht htc
    simpa only [norm_mul, norm_inv, Real.norm_eq_abs,
      abs_of_pos htc.1, abs_of_pos (show 0 < Real.exp (-1) / 2 by positivity)] using ht
  have hinv' : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 c) := by
    have hh := hinv.const_mul ((Real.exp (-1) / 2)⁻¹)
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (show 0 < Real.exp (-1) / 2 by positivity)),
      one_mul] using hh
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 c) := by
    simpa only [Real.rpow_neg_one] using hinv'
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hc).mp hpow
  norm_num at this

/-- The same obstruction with the ENNReal normalization used by the conditional
physical-majorant interface. No common exceptional set is assumed. -/
theorem no_finite_ennreal_rational_noise_majorant
    {b epsilonMax : ℝ} (hb : 0 < b) (he : 0 < epsilonMax)
    (M : ℝ → ℝ≥0∞) (hM : AEMeasurable M (volume.restrict (Ioo 0 b)))
    (hfinite : (∫⁻ t, M t ∂volume.restrict (Ioo 0 b)) ≠ ∞) :
    ¬ (∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) < epsilonMax →
      ∀ᵐ t ∂volume.restrict (Ioo 0 b),
        ENNReal.ofReal (Real.exp (-(t ^ 2) / (r : ℝ) ^ 2)) /
          ENNReal.ofReal (r : ℝ) ≤ M t) := by
  intro hdom
  apply no_integrable_rational_noise_majorant hb he (fun t => (M t).toReal)
    (integrable_toReal_of_lintegral_ne_top hM hfinite)
  intro r hr hre
  filter_upwards [hdom r hr hre, ae_lt_top' hM hfinite] with t ht htop
  apply (ENNReal.ofReal_le_iff_le_toReal htop.ne).mp
  simpa only [ENNReal.ofReal_div_of_pos hr] using ht

/-- Direct obstruction to a `Spec` instance whenever one physical cell contains
a one-sided neighbourhood of a regular quadratic maximum. -/
theorem no_physical_spec_cell_near_quadratic_peak
    {ι : Type*} [Countable ι] {S : Set ℝ} {ownerMass : ι → ℝ≥0∞}
    (P : VPSP.P2NSRSPhysicalMajorant.Spec volume S
      (fun ε t => ENNReal.ofReal (Real.exp (-(t ^ 2) / ε ^ 2)))
      ownerMass (fun ε => ENNReal.ofReal ε))
    (i : ι) {b : ℝ} (hb : 0 < b) (hcell : Ioo 0 b ⊆ P.cell i) : False := by
  have hmeas : AEMeasurable (P.majorant i) (volume.restrict (Ioo 0 b)) :=
    (P.measurable_majorant i).mono_measure (Measure.restrict_mono hcell le_rfl)
  have hfiniteCell : (∫⁻ t, P.majorant i t ∂volume.restrict (P.cell i)) ≠ ∞ :=
    ne_top_of_le_ne_top P.summable (ENNReal.le_tsum i)
  have hfinite : (∫⁻ t, P.majorant i t ∂volume.restrict (Ioo 0 b)) ≠ ∞ :=
    ne_top_of_le_ne_top hfiniteCell
      (lintegral_mono' (Measure.restrict_mono hcell le_rfl) le_rfl)
  apply no_finite_ennreal_rational_noise_majorant hb P.epsilonMax_pos
    (P.majorant i) hmeas hfinite
  intro r hr hre
  exact (P.dominates r hr hre i).filter_mono
    (ae_mono (Measure.restrict_mono hcell le_rfl))

#print axioms no_integrable_rational_noise_majorant
#print axioms no_finite_ennreal_rational_noise_majorant
#print axioms no_physical_spec_cell_near_quadratic_peak
end VPSP.P2GaussianPhysicalEnvelopeObstruction
