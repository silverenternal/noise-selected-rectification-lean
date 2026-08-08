import Research.NoiseSelectedRectification.P1GqIntrinsicCellTail

/-!
# Small-radius mass from one intrinsic `G_q` budget

This module isolates one valid measure-theoretic consequence of an intrinsic
geometric budget.  If a nonnegative base density `g0` is pointwise dominated
by `rho^q * Gq`, then its mass on `rho <= c * epsilon` is at most
`(c * epsilon)^q * integral Gq` and hence vanishes for positive `q`.

It is deliberately an algebra/measure lemma.  It does **not** construct a
radius function from a clean fibre, prove that a physical tube intersection is
contained in this sublevel set, or establish a cross-stratum incidence bound.
Those are the geometric O2 obligations to which this estimate may be applied
only after their literal radius-localization hypotheses are proved.
-/

namespace VPSP.P1SmallRadiusIncidenceBudget

open Filter Topology MeasureTheory Set

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The literal small-radius region.  It is only a sublevel set; it carries no
implicit assertion that it is a physical chart-incidence region. -/
def smallRadiusSet (rho : X → ℝ) (c epsilon : ℝ) : Set X :=
  {x | rho x ≤ c * epsilon}

theorem measurableSet_smallRadiusSet
    (rho : X → ℝ) (hrho_measurable : Measurable rho) (c epsilon : ℝ) :
    MeasurableSet (smallRadiusSet rho c epsilon) := by
  exact hrho_measurable measurableSet_Iic

/-- On the literal small-radius set, the radius-weighted `G_q` comparison
turns into the advertised `(c * epsilon)^q` domination.  The assumptions are
`μ`-a.e. so the result is usable with actual measurable densities rather than
pointwise representatives. -/
theorem ae_restrict_baseDensity_le_smallRadiusBudget
    (mu : Measure X) (g0 gq rho : X → ℝ) (q : ℕ) (c epsilon : ℝ)
    (hrho_measurable : Measurable rho) (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon)
    (hrho_nonneg : ∀ᵐ x ∂mu, 0 ≤ rho x)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hbase_le : ∀ᵐ x ∂mu, g0 x ≤ rho x ^ q * gq x) :
    g0 ≤ᵐ[mu.restrict (smallRadiusSet rho c epsilon)]
      fun x => (c * epsilon) ^ q * gq x := by
  apply (ae_restrict_iff' (measurableSet_smallRadiusSet rho hrho_measurable c epsilon)).2
  filter_upwards [hrho_nonneg, hgq_nonneg, hbase_le] with x hrho hgq hbase hx
  have hce : 0 ≤ c * epsilon := mul_nonneg hc hepsilon
  have hpow : rho x ^ q ≤ (c * epsilon) ^ q :=
    pow_le_pow_left₀ hrho hx q
  exact hbase.trans (mul_le_mul_of_nonneg_right hpow hgq)

/-- **Small-radius budget bound.**  This is the precise measure-theoretic
statement available from one `G_q` budget.  In particular, it neither assumes
nor concludes that the sublevel set is a physical incidence set. -/
theorem integralOn_smallRadiusSet_le_budget
    (mu : Measure X) (g0 gq rho : X → ℝ) (q : ℕ) (c epsilon : ℝ)
    (hrho_measurable : Measurable rho) (hg0_measurable : AEStronglyMeasurable g0 mu)
    (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon)
    (hg0_nonneg : ∀ᵐ x ∂mu, 0 ≤ g0 x)
    (hrho_nonneg : ∀ᵐ x ∂mu, 0 ≤ rho x)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hgq_integrable : Integrable gq mu)
    (hbase_le : ∀ᵐ x ∂mu, g0 x ≤ rho x ^ q * gq x) :
    ∫ x in smallRadiusSet rho c epsilon, g0 x ∂mu ≤
      (c * epsilon) ^ q * ∫ x, gq x ∂mu := by
  let s : Set X := smallRadiusSet rho c epsilon
  let k : ℝ := (c * epsilon) ^ q
  have hs : MeasurableSet s := measurableSet_smallRadiusSet rho hrho_measurable c epsilon
  have hk_nonneg : 0 ≤ k := pow_nonneg (mul_nonneg hc hepsilon) q
  have hbase_bound : g0 ≤ᵐ[mu.restrict s] fun x => k * gq x := by
    simpa only [s, k] using ae_restrict_baseDensity_le_smallRadiusBudget
      mu g0 gq rho q c epsilon hrho_measurable hc hepsilon
        hrho_nonneg hgq_nonneg hbase_le
  have hscaled_integrable : Integrable (fun x => k * gq x) (mu.restrict s) :=
    (hgq_integrable.const_mul k).integrableOn
  have hg0_integrable : Integrable g0 (mu.restrict s) := by
    apply hscaled_integrable.mono' hg0_measurable.restrict
    filter_upwards [ae_restrict_of_ae hg0_nonneg, hbase_bound] with x hg0 hbound
    rw [Real.norm_eq_abs, abs_of_nonneg hg0]
    exact hbound
  have hscaled_nonneg : ∀ᵐ x ∂mu, 0 ≤ k * gq x := by
    filter_upwards [hgq_nonneg] with x hgq
    exact mul_nonneg hk_nonneg hgq
  calc
    ∫ x in s, g0 x ∂mu ≤ ∫ x in s, k * gq x ∂mu :=
      setIntegral_mono_ae_restrict hg0_integrable hscaled_integrable hbase_bound
    _ ≤ ∫ x, k * gq x ∂mu :=
      setIntegral_le_integral (hgq_integrable.const_mul k) hscaled_nonneg
    _ = k * ∫ x, gq x ∂mu := integral_const_mul k gq

end

end VPSP.P1SmallRadiusIncidenceBudget
