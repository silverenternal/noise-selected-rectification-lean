import Research.NoiseSelectedRectification.R7ScalarPhysicalPosteriorObjects20260923
import Research.NoiseSelectedRectification.R7MeasureMapFromIntegrals20260923

/-!
# Finite normal-coordinate scale transport

For a fixed positive R7 normal coefficient, this module upgrades the certified
Bochner rescaling formula to a genuine `ENNReal` pushforward equality on every
measurable target window whose two displayed restricted measures are finite.
The finite-mass hypotheses are retained deliberately: they are what make
indicator integrals faithful measures.
-/

namespace VPSP.R7FiniteNormalScaleMap20260923

open MeasureTheory Set
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7MeasureMapFromIntegrals20260923
open scoped ENNReal
noncomputable section

/-- The fixed-fibre R7 normal coordinate `u = a*y/eps`. -/
def normalScaleMap (a eps : ℝ) (y : ℝ) : ℝ := a * y / eps

/-- Lebesgue source restricted to the inverse image of a target window. -/
def source (a eps : ℝ) (J : Set ℝ) : Measure ℝ :=
  volume.restrict (normalScaleMap a eps ⁻¹' J)

/-- The target window with the reciprocal Jacobian density. -/
def target (a eps : ℝ) (J : Set ℝ) : Measure ℝ :=
  (volume.withDensity fun _ : ℝ => ENNReal.ofReal (eps / a)).restrict J

lemma measurable_normalScaleMap (a eps : ℝ) : Measurable (normalScaleMap a eps) := by
  unfold normalScaleMap
  fun_prop

lemma measurable_normalScaleDensity (a eps : ℝ) :
    Measurable (fun _ : ℝ => ENNReal.ofReal (eps / a)) := by fun_prop

lemma source_indicator_eq (a eps : ℝ) (J s : Set ℝ) (hJ : MeasurableSet J) :
    (∫ y, (normalScaleMap a eps ⁻¹' s).indicator (1 : ℝ → ℝ) y ∂source a eps J) =
      ∫ y, (J ∩ s).indicator (1 : ℝ → ℝ) (normalScaleMap a eps y) := by
  have hmap : Measurable (normalScaleMap a eps) := measurable_normalScaleMap a eps
  have hrestrict : MeasurableSet (normalScaleMap a eps ⁻¹' J) := hJ.preimage hmap
  unfold source
  rw [← integral_indicator hrestrict]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hJY : normalScaleMap a eps y ∈ J <;>
    by_cases hsY : normalScaleMap a eps y ∈ s <;>
    simp [Set.indicator, hJY, hsY]

lemma target_indicator_eq (a eps : ℝ) (J s : Set ℝ) (ha : 0 < a) (heps : 0 < eps)
    (hJ : MeasurableSet J) :
    (∫ u, s.indicator (1 : ℝ → ℝ) u ∂target a eps J) =
      (eps / a) * ∫ u, (J ∩ s).indicator (1 : ℝ → ℝ) u := by
  unfold target
  rw [← integral_indicator hJ]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with u
    simp only [smul_eq_mul, Set.indicator, Set.mem_inter_iff, Pi.one_apply]
    rw [ENNReal.toReal_ofReal]
    · by_cases hJY : u ∈ J <;> by_cases hsY : u ∈ s <;>
        simp [hJY, hsY]
    · exact div_nonneg heps.le ha.le
  · exact measurable_normalScaleDensity a eps
  · filter_upwards [] with u
    exact ENNReal.ofReal_ne_top.lt_top

lemma indicator_transport (a eps : ℝ) (J s : Set ℝ) (ha : 0 < a) (heps : 0 < eps)
    (hJ : MeasurableSet J) :
    (∫ y, (normalScaleMap a eps ⁻¹' s).indicator (1 : ℝ → ℝ) y ∂source a eps J) =
      ∫ u, s.indicator (1 : ℝ → ℝ) u ∂target a eps J := by
  rw [source_indicator_eq a eps J s hJ, target_indicator_eq a eps J s ha heps hJ]
  exact integral_comp_normalRescale _ ha heps

/-- The fixed positive normal-coordinate rescaling is a true pushforward on
any measurable finite window. -/
theorem map_normalScale_eq_target_of_finite (a eps : ℝ) (J : Set ℝ)
    (ha : 0 < a) (heps : 0 < eps) (hJ : MeasurableSet J)
    (hsource : source a eps J Set.univ ≠ (⊤ : ENNReal))
    (htarget : target a eps J Set.univ ≠ (⊤ : ENNReal)) :
    Measure.map (normalScaleMap a eps) (source a eps J) = target a eps J := by
  apply map_eq_of_indicator_integral_eq (source a eps J) (target a eps J)
    (normalScaleMap a eps)
  · exact measurable_normalScaleMap a eps
  · exact hsource
  · exact htarget
  · intro s hs
    exact indicator_transport a eps J s ha heps hJ

lemma normalScale_preimage_Icc_subset (a eps c d : ℝ) (ha : 0 < a) (heps : 0 < eps) :
    normalScaleMap a eps ⁻¹' Icc c d ⊆ Icc ((eps / a) * c) ((eps / a) * d) := by
  intro y hy
  have hscale : 0 ≤ eps / a := (div_pos heps ha).le
  have hinv : (eps / a) * normalScaleMap a eps y = y := by
    unfold normalScaleMap
    field_simp
  constructor
  · rw [← hinv]
    exact mul_le_mul_of_nonneg_left hy.1 hscale
  · rw [← hinv]
    exact mul_le_mul_of_nonneg_left hy.2 hscale

lemma source_Icc_ne_top (a eps c d : ℝ) (ha : 0 < a) (heps : 0 < eps) :
    source a eps (Icc c d) Set.univ ≠ (⊤ : ENNReal) := by
  rw [source, Measure.restrict_apply_univ]
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (normalScale_preimage_Icc_subset a eps c d ha heps))
  exact isCompact_Icc.measure_lt_top

lemma target_Icc_ne_top (a eps c d : ℝ) (ha : 0 < a) (heps : 0 < eps) :
    target a eps (Icc c d) Set.univ ≠ (⊤ : ENNReal) := by
  rw [target, Measure.restrict_apply_univ]
  rw [← Measure.restrict_apply_univ]
  rw [restrict_withDensity measurableSet_Icc]
  rw [← withDensity_indicator measurableSet_Icc]
  let q : NNReal := ⟨eps / a, div_nonneg heps.le ha.le⟩
  have hq : ENNReal.ofReal (eps / a) = (q : ENNReal) := by
    exact ENNReal.ofReal_eq_coe_nnreal (div_nonneg heps.le ha.le)
  have hfinite : (∫⁻ u : ℝ,
      (Icc c d).indicator (fun _ => ENNReal.ofReal (eps / a)) u ∂volume) ≠ (⊤ : ENNReal) := by
    apply ne_of_lt
    calc
      ∫⁻ u : ℝ, (Icc c d).indicator (fun _ => ENNReal.ofReal (eps / a)) u ∂volume =
          ∫⁻ u : ℝ, (Icc c d).indicator (fun _ => (q : ENNReal)) u ∂volume := by
            congr 1
            funext u
            rw [hq]
      _ = (q : ENNReal) * volume (Icc c d) :=
            lintegral_indicator_const measurableSet_Icc q
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top isCompact_Icc.measure_lt_top
  exact (isFiniteMeasure_withDensity hfinite).measure_univ_lt_top.ne

/-- On a closed finite normal-coordinate window the linear R7 rescaling has
an unconditional `ENNReal` pushforward formula. -/
theorem map_normalScale_source_Icc_eq_target (a eps c d : ℝ)
    (ha : 0 < a) (heps : 0 < eps) :
    Measure.map (normalScaleMap a eps) (source a eps (Icc c d)) = target a eps (Icc c d) := by
  apply map_normalScale_eq_target_of_finite a eps (Icc c d) ha heps measurableSet_Icc
  · exact source_Icc_ne_top a eps c d ha heps
  · exact target_Icc_ne_top a eps c d ha heps

end
end VPSP.R7FiniteNormalScaleMap20260923

#print axioms VPSP.R7FiniteNormalScaleMap20260923.map_normalScale_eq_target_of_finite
