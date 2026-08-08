import Research.NoiseSelectedRectification.P1CountableFiniteNormalTubeMass

/-!
# Factorwise intrinsic budgets for countable finite-normal atlases

The chart budget in `P1CountableFiniteNormalTubeMass` is an exact expression
of the tangential integral and the reciprocal of every normal scale.  This
module gives a genuinely factorwise sufficient condition for its summability:
it assumes decay of the actual tangential integral and lower bounds on each
normal scale, then derives—not stores—the countable budget majorant.
-/

namespace VPSP.P1FiniteNormalIntrinsicBudget

open Filter Topology MeasureTheory
open scoped BigOperators
open VPSP.P1CountableFiniteNormalTubeMass

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- A checkable uniform positive regime for a fixed finite-rank countable
atlas.  It contains no sequence of chart masses or chart envelopes: the
tangential field is the literal integral used by the local COV theorem, and
the lower scales are kept coordinatewise. -/
structure UniformFiniteNormalGeometryRegime {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q) where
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
    (∫ s : ℝ, data.tangential i s ∂volume) ≤
      tangential_amplitude * Real.exp (-decay * depth i)

/-- The factorwise scale-free coefficient induced by the regime. -/
def uniformFiniteNormalAmplitude {q : ℕ}
    {data : CountableFiniteNormalTubeData (G := G) q}
    (regime : UniformFiniteNormalGeometryRegime data) : ℝ :=
  regime.tangential_amplitude *
    ∏ k, (2 * Real.sqrt (2 * Real.pi)) / regime.normalScaleFloor k

theorem uniformFiniteNormalAmplitude_nonneg {q : ℕ}
    {data : CountableFiniteNormalTubeData (G := G) q}
    (regime : UniformFiniteNormalGeometryRegime data) :
    0 ≤ uniformFiniteNormalAmplitude regime := by
  unfold uniformFiniteNormalAmplitude
  apply mul_nonneg regime.tangential_amplitude_nonneg
  exact Finset.prod_nonneg fun k _ => by
    exact div_nonneg (by positivity) (regime.normalScaleFloor_pos k).le

theorem scaleFreeChartBudget_nonneg {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q) (i : ℕ) :
    0 ≤ scaleFreeChartBudget data i := by
  unfold scaleFreeChartBudget
  apply mul_nonneg
  · exact integral_nonneg_of_ae <| ae_of_all volume (data.tangential_nonneg i)
  · exact Finset.prod_nonneg fun k _ =>
      div_nonneg (by positivity) (data.normalScale_pos i k).le

/-- Factorwise scale floors dominate the true normal reciprocal product in
the only direction valid for an upper mass bound. -/
theorem normalScale_product_le_uniformFloorProduct {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q)
    (regime : UniformFiniteNormalGeometryRegime data) (i : ℕ) :
    (∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k) ≤
      ∏ k, (2 * Real.sqrt (2 * Real.pi)) / regime.normalScaleFloor k := by
  apply Finset.prod_le_prod
  · intro k _
    exact div_nonneg (by positivity) (data.normalScale_pos i k).le
  · intro k _
    exact div_le_div_of_nonneg_left (by positivity)
      (regime.normalScaleFloor_pos k) (regime.normalScaleFloor_le i k)

/-- The actual scale-free finite-normal chart budget is controlled by a
Gaussian/exponential exhaustion derived from its separate geometric factors.
No ambient likelihood envelope or budget summability is assumed. -/
theorem scaleFreeChartBudget_le_uniformExponential {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q)
    (regime : UniformFiniteNormalGeometryRegime data) (i : ℕ) :
    scaleFreeChartBudget data i ≤
      uniformFiniteNormalAmplitude regime * Real.exp (-regime.decay * regime.depth i) := by
  have hprod_nonneg : 0 ≤ ∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k :=
    Finset.prod_nonneg fun k _ => div_nonneg (by positivity) (data.normalScale_pos i k).le
  have hright_nonneg : 0 ≤ regime.tangential_amplitude *
      Real.exp (-regime.decay * regime.depth i) :=
    mul_nonneg regime.tangential_amplitude_nonneg (Real.exp_nonneg _)
  unfold scaleFreeChartBudget uniformFiniteNormalAmplitude
  calc
    (∫ s : ℝ, data.tangential i s ∂volume) *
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

/-- A proper Gaussian/exponential exhaustion therefore makes the displayed
finite-normal budget summable. -/
theorem summable_scaleFreeChartBudget_of_uniformFiniteNormalGeometryRegime
    {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (regime : UniformFiniteNormalGeometryRegime data) :
    Summable (scaleFreeChartBudget data) := by
  have hdecay : -regime.decay < 0 := neg_lt_zero.mpr regime.decay_pos
  have hGaussian : Summable (fun i : ℕ =>
      Real.exp ((-regime.decay) * regime.depth i)) :=
    Real.summable_exp_nat_mul_of_ge hdecay regime.depth_dominates_index
  have hscaled : Summable (fun i : ℕ =>
      uniformFiniteNormalAmplitude regime *
        Real.exp ((-regime.decay) * regime.depth i)) :=
    hGaussian.mul_left _
  apply hscaled.of_nonneg_of_le (scaleFreeChartBudget_nonneg data)
  intro i
  simpa only [neg_mul] using scaleFreeChartBudget_le_uniformExponential data regime i

end

end VPSP.P1FiniteNormalIntrinsicBudget

#print axioms VPSP.P1FiniteNormalIntrinsicBudget.normalScale_product_le_uniformFloorProduct
#print axioms VPSP.P1FiniteNormalIntrinsicBudget.scaleFreeChartBudget_le_uniformExponential
#print axioms VPSP.P1FiniteNormalIntrinsicBudget.summable_scaleFreeChartBudget_of_uniformFiniteNormalGeometryRegime
