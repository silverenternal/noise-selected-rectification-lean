import Research.NoiseSelectedRectification.R7FiniteNormalScaleMap20260923

/-!
# Finite weighted normal-coordinate transport

This upgrades the fixed R7 normal-coordinate Jacobian formula to every
nonnegative measurable fibre weight, conditional on finite source and target
window masses.  It is the exact `ENNReal` fibre-indicator COV needed by the
skew-bind interface.
-/
namespace VPSP.R7FiniteNormalScaleMap20260923
open MeasureTheory Set
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7MeasureMapFromIntegrals20260923
open scoped ENNReal
noncomputable section

def weightedSource (a eps : ℝ) (k : ℝ → ℝ) (J : Set ℝ) : Measure ℝ :=
  (volume.withDensity fun y => ENNReal.ofReal (k y)).restrict (normalScaleMap a eps ⁻¹' J)
def weightedTarget (a eps : ℝ) (k : ℝ → ℝ) (J : Set ℝ) : Measure ℝ :=
  (volume.withDensity fun u => ENNReal.ofReal ((eps / a) * k (eps / a * u))).restrict J

lemma weightedSource_indicator_eq (a eps : ℝ) (k : ℝ → ℝ) (J s : Set ℝ)
    (hk : Measurable k) (hk0 : ∀ y, 0 ≤ k y) (hJ : MeasurableSet J) :
    (∫ y, (normalScaleMap a eps ⁻¹' s).indicator (1 : ℝ → ℝ) y ∂weightedSource a eps k J) =
      ∫ y, (J ∩ s).indicator (1 : ℝ → ℝ) (normalScaleMap a eps y) * k y := by
  have hmap := measurable_normalScaleMap a eps
  have hrest : MeasurableSet (normalScaleMap a eps ⁻¹' J) := hJ.preimage hmap
  unfold weightedSource
  rw [← integral_indicator hrest]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards [] with y
    rw [ENNReal.toReal_ofReal (hk0 y)]
    by_cases hJy : normalScaleMap a eps y ∈ J <;>
      by_cases hsy : normalScaleMap a eps y ∈ s <;>
      simp [Set.indicator, hJy, hsy]
  · exact hk.ennreal_ofReal
  · filter_upwards [] with y
    exact ENNReal.ofReal_ne_top.lt_top

lemma weightedTarget_indicator_eq (a eps : ℝ) (k : ℝ → ℝ) (J s : Set ℝ)
    (ha : 0 < a) (heps : 0 < eps) (hk : Measurable k) (hk0 : ∀ y, 0 ≤ k y)
    (hJ : MeasurableSet J) :
    (∫ u, s.indicator (1 : ℝ → ℝ) u ∂weightedTarget a eps k J) =
      (eps / a) * ∫ u, (J ∩ s).indicator (1 : ℝ → ℝ) u * k (eps / a * u) := by
  have hq : Measurable (fun u : ℝ => (eps / a) * k (eps / a * u)) := by fun_prop
  unfold weightedTarget
  rw [← integral_indicator hJ]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with u
    rw [ENNReal.toReal_ofReal]
    · by_cases hJu : u ∈ J <;> by_cases hsu : u ∈ s <;> simp [Set.indicator, hJu, hsu]
    · exact mul_nonneg (div_nonneg heps.le ha.le) (hk0 _)
  · exact hq.ennreal_ofReal
  · filter_upwards [] with u
    exact ENNReal.ofReal_ne_top.lt_top

lemma weighted_indicator_transport (a eps : ℝ) (k : ℝ → ℝ) (J s : Set ℝ)
    (ha : 0 < a) (heps : 0 < eps) (hk : Measurable k) (hk0 : ∀ y, 0 ≤ k y)
    (hJ : MeasurableSet J) :
    (∫ y, (normalScaleMap a eps ⁻¹' s).indicator (1 : ℝ → ℝ) y ∂weightedSource a eps k J) =
      ∫ u, s.indicator (1 : ℝ → ℝ) u ∂weightedTarget a eps k J := by
  rw [weightedSource_indicator_eq a eps k J s hk hk0 hJ,
    weightedTarget_indicator_eq a eps k J s ha heps hk hk0 hJ]
  have h := integral_comp_normalRescale_mul ((J ∩ s).indicator (1 : ℝ → ℝ)) k ha heps
  exact h

/-- A nonnegative measurable fibre density transports through the positive
normal scale on any window for which both weighted restrictions are finite. -/
theorem map_weighted_normalScale_eq_target_of_finite (a eps : ℝ) (k : ℝ → ℝ) (J : Set ℝ)
    (ha : 0 < a) (heps : 0 < eps) (hk : Measurable k) (hk0 : ∀ y, 0 ≤ k y)
    (hJ : MeasurableSet J)
    (hsource : weightedSource a eps k J Set.univ ≠ (⊤ : ENNReal))
    (htarget : weightedTarget a eps k J Set.univ ≠ (⊤ : ENNReal)) :
    Measure.map (normalScaleMap a eps) (weightedSource a eps k J) = weightedTarget a eps k J := by
  apply map_eq_of_indicator_integral_eq (weightedSource a eps k J) (weightedTarget a eps k J)
    (normalScaleMap a eps)
  · exact measurable_normalScaleMap a eps
  · exact hsource
  · exact htarget
  · intro s hs
    exact weighted_indicator_transport a eps k J s ha heps hk hk0 hJ

#print axioms VPSP.R7FiniteNormalScaleMap20260923.map_weighted_normalScale_eq_target_of_finite
end
end VPSP.R7FiniteNormalScaleMap20260923
