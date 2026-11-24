import Research.NoiseSelectedRectification.P1CountableGeneralFiniteNormalTubeMass

/-!
# Factorwise budgets for arbitrary tangent-by-normal countable atlases

This is the fully finite-dimensional version of the intrinsic budget bridge:
the Gaussian decay is imposed on the actual tangential integral in whatever
finite tangential dimension the chart has, while normal scales remain
coordinatewise rather than being compressed to a minimum-scale power.
-/

namespace VPSP.P1GeneralFiniteNormalIntrinsicBudget

open Filter Topology MeasureTheory
open scoped BigOperators
open VPSP.P1CountableGeneralFiniteNormalTubeMass
open VPSP.P1GeneralFiniteNormalTube

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

structure UniformGeneralFiniteNormalGeometryRegime {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) where
  depth : ℕ → ℝ
  depth_dominates_index : ∀ i : ℕ, (i : ℝ) ≤ depth i
  decay : ℝ
  decay_pos : 0 < decay
  tangential_amplitude : ℝ
  tangential_amplitude_nonneg : 0 ≤ tangential_amplitude
  normalScaleFloor : Fin q → ℝ
  normalScaleFloor_pos : ∀ k, 0 < normalScaleFloor k
  normalScaleFloor_le : ∀ i k, normalScaleFloor k ≤ data.normalScale i k
  tangential_integral_le : ∀ i,
    (∫ s : FiniteTangentCoordinate p, data.tangential i s ∂volume) ≤
      tangential_amplitude * Real.exp (-decay * depth i)

def uniformGeneralFiniteNormalAmplitude {p q : ℕ}
    {data : CountableGeneralFiniteNormalTubeData (G := G) p q}
    (regime : UniformGeneralFiniteNormalGeometryRegime data) : ℝ :=
  regime.tangential_amplitude *
    ∏ k, (2 * Real.sqrt (2 * Real.pi)) / regime.normalScaleFloor k

theorem uniformGeneralFiniteNormalAmplitude_nonneg {p q : ℕ}
    {data : CountableGeneralFiniteNormalTubeData (G := G) p q}
    (regime : UniformGeneralFiniteNormalGeometryRegime data) :
    0 ≤ uniformGeneralFiniteNormalAmplitude regime := by
  unfold uniformGeneralFiniteNormalAmplitude
  apply mul_nonneg regime.tangential_amplitude_nonneg
  exact Finset.prod_nonneg fun k _ =>
    div_nonneg (by positivity) (regime.normalScaleFloor_pos k).le

theorem normalScale_product_le_uniformFloorProduct {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (regime : UniformGeneralFiniteNormalGeometryRegime data) (i : ℕ) :
    (∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k) ≤
      ∏ k, (2 * Real.sqrt (2 * Real.pi)) / regime.normalScaleFloor k := by
  apply Finset.prod_le_prod
  · intro k _
    exact div_nonneg (by positivity) (data.normalScale_pos i k).le
  · intro k _
    exact div_le_div_of_nonneg_left (by positivity)
      (regime.normalScaleFloor_pos k) (regime.normalScaleFloor_le i k)

theorem scaleFreeChartBudget_le_uniformExponential {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (regime : UniformGeneralFiniteNormalGeometryRegime data) (i : ℕ) :
    scaleFreeChartBudget data i ≤
      uniformGeneralFiniteNormalAmplitude regime * Real.exp (-regime.decay * regime.depth i) := by
  have hprod_nonneg : 0 ≤ ∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k :=
    Finset.prod_nonneg fun k _ => div_nonneg (by positivity) (data.normalScale_pos i k).le
  have hright_nonneg : 0 ≤ regime.tangential_amplitude *
      Real.exp (-regime.decay * regime.depth i) :=
    mul_nonneg regime.tangential_amplitude_nonneg (Real.exp_nonneg _)
  unfold scaleFreeChartBudget uniformGeneralFiniteNormalAmplitude
  calc
    (∫ s : FiniteTangentCoordinate p, data.tangential i s ∂volume) *
        ∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k ≤
      (regime.tangential_amplitude * Real.exp (-regime.decay * regime.depth i)) *
        ∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k :=
      mul_le_mul_of_nonneg_right (regime.tangential_integral_le i) hprod_nonneg
    _ ≤ (regime.tangential_amplitude * Real.exp (-regime.decay * regime.depth i)) *
        ∏ k, (2 * Real.sqrt (2 * Real.pi)) / regime.normalScaleFloor k :=
      mul_le_mul_of_nonneg_left
        (normalScale_product_le_uniformFloorProduct data regime i) hright_nonneg
    _ = (regime.tangential_amplitude *
        ∏ k, (2 * Real.sqrt (2 * Real.pi)) / regime.normalScaleFloor k) *
        Real.exp (-regime.decay * regime.depth i) := by ring

theorem summable_scaleFreeChartBudget_of_uniformGeneralFiniteNormalGeometryRegime
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (regime : UniformGeneralFiniteNormalGeometryRegime data) :
    Summable (scaleFreeChartBudget data) := by
  have hdecay : -regime.decay < 0 := neg_lt_zero.mpr regime.decay_pos
  have hGaussian : Summable (fun i : ℕ =>
      Real.exp ((-regime.decay) * regime.depth i)) :=
    Real.summable_exp_nat_mul_of_ge hdecay regime.depth_dominates_index
  have hscaled : Summable (fun i : ℕ =>
      uniformGeneralFiniteNormalAmplitude regime *
        Real.exp ((-regime.decay) * regime.depth i)) :=
    hGaussian.mul_left _
  apply hscaled.of_nonneg_of_le (scaleFreeChartBudget_nonneg data)
  intro i
  simpa only [neg_mul] using scaleFreeChartBudget_le_uniformExponential data regime i

/-- A nonuniform spectral regime.  Instead of a uniform lower bound on every
normal scale, it controls the actual tangential integral relative to the
product of the chart's own normal scales.  Once those scales are identified
with singular values, that product is precisely the local Gram factor. -/
structure SpectralGeneralFiniteNormalGeometryRegime {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) where
  depth : ℕ → ℝ
  depth_dominates_index : ∀ i : ℕ, (i : ℝ) ≤ depth i
  decay : ℝ
  decay_pos : 0 < decay
  amplitude : ℝ
  amplitude_nonneg : 0 ≤ amplitude
  tangential_integral_le_spectral_decay : ∀ i,
    (∫ s : FiniteTangentCoordinate p, data.tangential i s ∂volume) ≤
      amplitude * Real.exp (-decay * depth i) * ∏ k, data.normalScale i k

def spectralGeneralFiniteNormalAmplitude {q : ℕ}
    (amplitude : ℝ) : ℝ :=
  amplitude * ∏ _ : Fin q, 2 * Real.sqrt (2 * Real.pi)

theorem spectralGeneralFiniteNormalAmplitude_nonneg {q : ℕ}
    (amplitude : ℝ) (hamplitude : 0 ≤ amplitude) :
    0 ≤ spectralGeneralFiniteNormalAmplitude (q := q) amplitude := by
  unfold spectralGeneralFiniteNormalAmplitude
  exact mul_nonneg hamplitude (Finset.prod_nonneg fun _ _ => by positivity)

private theorem scale_product_cancels_reciprocal_product {q : ℕ}
    (a : Fin q → ℝ) (ha : ∀ k, 0 < a k) :
    (∏ k, a k) * ∏ k, (2 * Real.sqrt (2 * Real.pi)) / a k =
      ∏ _ : Fin q, 2 * Real.sqrt (2 * Real.pi) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  field_simp [ne_of_gt (ha k)]

/-- The scale-free mass budget follows from the nonuniform spectral condition
with no minimum-scale coarsening. -/
theorem scaleFreeChartBudget_le_spectralExponential {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (regime : SpectralGeneralFiniteNormalGeometryRegime data) (i : ℕ) :
    scaleFreeChartBudget data i ≤
      spectralGeneralFiniteNormalAmplitude (q := q) regime.amplitude *
        Real.exp (-regime.decay * regime.depth i) := by
  have hreciprocal_nonneg : 0 ≤ ∏ k,
      (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k :=
    Finset.prod_nonneg fun k _ => div_nonneg (by positivity) (data.normalScale_pos i k).le
  unfold scaleFreeChartBudget spectralGeneralFiniteNormalAmplitude
  calc
    (∫ s : FiniteTangentCoordinate p, data.tangential i s ∂volume) *
        ∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k ≤
      (regime.amplitude * Real.exp (-regime.decay * regime.depth i) *
        ∏ k, data.normalScale i k) *
        ∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k :=
      mul_le_mul_of_nonneg_right (regime.tangential_integral_le_spectral_decay i)
        hreciprocal_nonneg
    _ = regime.amplitude * Real.exp (-regime.decay * regime.depth i) *
        ((∏ k, data.normalScale i k) *
          ∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k) := by
      ring
    _ = regime.amplitude * Real.exp (-regime.decay * regime.depth i) *
        (∏ _ : Fin q, 2 * Real.sqrt (2 * Real.pi)) := by
      rw [scale_product_cancels_reciprocal_product (data.normalScale i)
        (data.normalScale_pos i)]
    _ = (regime.amplitude * ∏ _ : Fin q, 2 * Real.sqrt (2 * Real.pi)) *
        Real.exp (-regime.decay * regime.depth i) := by ring

/-- The nonuniform spectral condition proves countable budget summability and
therefore gives a real alternative to the overly restrictive uniform-floor
regime. -/
theorem summable_scaleFreeChartBudget_of_spectralGeneralFiniteNormalGeometryRegime
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (regime : SpectralGeneralFiniteNormalGeometryRegime data) :
    Summable (scaleFreeChartBudget data) := by
  have hdecay : -regime.decay < 0 := neg_lt_zero.mpr regime.decay_pos
  have hGaussian : Summable (fun i : ℕ =>
      Real.exp ((-regime.decay) * regime.depth i)) :=
    Real.summable_exp_nat_mul_of_ge hdecay regime.depth_dominates_index
  have hscaled : Summable (fun i : ℕ =>
      spectralGeneralFiniteNormalAmplitude (q := q) regime.amplitude *
        Real.exp ((-regime.decay) * regime.depth i)) :=
    hGaussian.mul_left _
  apply hscaled.of_nonneg_of_le (scaleFreeChartBudget_nonneg data)
  intro i
  simpa only [neg_mul] using scaleFreeChartBudget_le_spectralExponential data regime i

end

end VPSP.P1GeneralFiniteNormalIntrinsicBudget

#print axioms VPSP.P1GeneralFiniteNormalIntrinsicBudget.scaleFreeChartBudget_le_uniformExponential
#print axioms VPSP.P1GeneralFiniteNormalIntrinsicBudget.summable_scaleFreeChartBudget_of_uniformGeneralFiniteNormalGeometryRegime
#print axioms VPSP.P1GeneralFiniteNormalIntrinsicBudget.scaleFreeChartBudget_le_spectralExponential
#print axioms VPSP.P1GeneralFiniteNormalIntrinsicBudget.summable_scaleFreeChartBudget_of_spectralGeneralFiniteNormalGeometryRegime
