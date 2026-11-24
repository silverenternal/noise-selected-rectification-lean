import Research.NoiseSelectedRectification.P2TwoContactLocalization

namespace VPSP.P2ThreeRegionSelection

open Filter Topology

noncomputable section

/-- A lower quartic-scale contribution makes the denominator strictly positive. -/
theorem quartic_positive_of_lower {quartic : ℝ → ℝ} {c epsilon : ℝ}
    (hc : 0 < c) (hepsilon : 0 < epsilon)
    (hlower : c * epsilon ^ ((4 : ℝ)⁻¹) ≤ quartic epsilon) :
    0 < quartic epsilon := by
  have hpow : 0 < epsilon ^ ((4 : ℝ)⁻¹) := Real.rpow_pos_of_pos hepsilon _
  exact lt_of_lt_of_le (mul_pos hc hpow) hlower

/-- A quadratic-scale term is eventually negligible compared to any contribution
with a positive quartic-scale lower bound.  This lemma only uses inequalities,
so it applies to weighted integrals as soon as their local bounds are supplied. -/
theorem quadratic_over_quartic_le {quadratic quartic : ℝ → ℝ}
    {A c epsilon : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hepsilon : 0 < epsilon)
    (hquadratic : quadratic epsilon ≤ A * epsilon ^ ((2 : ℝ)⁻¹))
    (hquartic : c * epsilon ^ ((4 : ℝ)⁻¹) ≤ quartic epsilon) :
    quadratic epsilon / quartic epsilon ≤ (A / c) * epsilon ^ ((4 : ℝ)⁻¹) := by
  have hq : 0 < quartic epsilon := quartic_positive_of_lower hc hepsilon hquartic
  have hp4 : epsilon ^ ((4 : ℝ)⁻¹) ≠ 0 :=
    (Real.rpow_pos_of_pos hepsilon _).ne'
  apply (div_le_iff₀ hq).mpr
  calc
    quadratic epsilon ≤ A * epsilon ^ ((2 : ℝ)⁻¹) := hquadratic
    _ = ((A / c) * epsilon ^ ((4 : ℝ)⁻¹)) *
        (c * epsilon ^ ((4 : ℝ)⁻¹)) := by
      rw [show ((2 : ℝ)⁻¹) = ((4 : ℝ)⁻¹) + ((4 : ℝ)⁻¹) by norm_num,
        Real.rpow_add hepsilon]
      field_simp
    _ ≤ ((A / c) * epsilon ^ ((4 : ℝ)⁻¹)) * quartic epsilon := by
      apply mul_le_mul_of_nonneg_left hquartic
      exact mul_nonneg (div_nonneg hA hc.le) (Real.rpow_nonneg hepsilon.le _)

/-- The preceding explicit comparison tends to zero at vanishing positive noise. -/
theorem tendsto_quadratic_over_quartic_zero {quadratic quartic : ℝ → ℝ}
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ quadratic epsilon)
    (hquadratic : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      quadratic epsilon ≤ A * epsilon ^ ((2 : ℝ)⁻¹))
    (hquartic : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      c * epsilon ^ ((4 : ℝ)⁻¹) ≤ quartic epsilon) :
    Tendsto (fun epsilon => quadratic epsilon / quartic epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmajor : Tendsto (fun epsilon : ℝ => (A / c) * epsilon ^ ((4 : ℝ)⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow : Tendsto (fun epsilon : ℝ => epsilon ^ ((4 : ℝ)⁻¹))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow (by norm_num : (4 : ℝ)⁻¹ ≠ 0)] using
        (Real.continuousAt_rpow_const 0 ((4 : ℝ)⁻¹) (Or.inr (by norm_num : 0 ≤ (4 : ℝ)⁻¹))).tendsto.mono_left
          nhdsWithin_le_nhds
    simpa using hpow.const_mul (A / c)
  have hpositive : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 < epsilon := by
    exact self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
  · filter_upwards [hnonneg, hquartic, hpositive] with epsilon hnonneg hquartic hepsilon
    exact div_nonneg hnonneg (le_of_lt (quartic_positive_of_lower hc hepsilon hquartic))
  · filter_upwards [hquadratic, hquartic, hpositive] with epsilon hquadratic hquartic hepsilon
    exact quadratic_over_quartic_le hA hc hepsilon hquadratic hquartic

/-- Any separately controlled exterior term inherits an explicit ratio bound
from the same quartic lower bound. -/
theorem exterior_over_quartic_le {exterior quartic envelope : ℝ → ℝ}
    {c epsilon : ℝ} (hc : 0 < c) (hepsilon : 0 < epsilon)
    (henvelope : 0 ≤ envelope epsilon)
    (hexterior : exterior epsilon ≤ envelope epsilon)
    (hquartic : c * epsilon ^ ((4 : ℝ)⁻¹) ≤ quartic epsilon) :
    exterior epsilon / quartic epsilon ≤
      envelope epsilon / (c * epsilon ^ ((4 : ℝ)⁻¹)) := by
  have hq : 0 < quartic epsilon := quartic_positive_of_lower hc hepsilon hquartic
  have hbase : 0 < c * epsilon ^ ((4 : ℝ)⁻¹) :=
    mul_pos hc (Real.rpow_pos_of_pos hepsilon _)
  calc
    exterior epsilon / quartic epsilon ≤ envelope epsilon / quartic epsilon :=
      (div_le_div_iff_of_pos_right hq).mpr hexterior
    _ ≤ envelope epsilon / (c * epsilon ^ ((4 : ℝ)⁻¹)) := by
      apply (div_le_div_iff₀ hq hbase).mpr
      exact mul_le_mul_of_nonneg_left hquartic henvelope

/-- A vanishing nonnegative exterior envelope yields a vanishing exterior to
quartic ratio.  The theorem deliberately leaves the envelope asymptotic as an
input, so exponential, stretched-exponential, and other tails share one API. -/
theorem tendsto_exterior_over_quartic_zero {exterior quartic envelope : ℝ → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ exterior epsilon)
    (henvelope : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ envelope epsilon)
    (hexterior : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), exterior epsilon ≤ envelope epsilon)
    (hquartic : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      c * epsilon ^ ((4 : ℝ)⁻¹) ≤ quartic epsilon)
    (henvelope_zero : Tendsto (fun epsilon =>
      envelope epsilon / (c * epsilon ^ ((4 : ℝ)⁻¹))) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon => exterior epsilon / quartic epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpositive : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 < epsilon := by
    exact self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henvelope_zero
  · filter_upwards [hnonneg, hquartic, hpositive] with epsilon hnonneg hquartic hepsilon
    exact div_nonneg hnonneg (le_of_lt (quartic_positive_of_lower hc hepsilon hquartic))
  · filter_upwards [henvelope, hexterior, hquartic, hpositive] with epsilon henvelope hexterior hquartic hepsilon
    exact exterior_over_quartic_le hc hepsilon henvelope hexterior hquartic

/-- Pointwise three-region selection estimate.  If the quartic region is
positive, the normalized mass lost to the other two regions is bounded by the
sum of their ratios to that region. -/
theorem normalized_quartic_deficit_le {quadratic quartic exterior : ℝ}
    (hquadratic : 0 ≤ quadratic) (hquartic : 0 < quartic) (hexterior : 0 ≤ exterior) :
    0 ≤ 1 - quartic / (quadratic + quartic + exterior) ∧
      1 - quartic / (quadratic + quartic + exterior) ≤
        quadratic / quartic + exterior / quartic := by
  have htotal : 0 < quadratic + quartic + exterior := by linarith
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_one₀ htotal).mpr
    linarith
  · rw [show quadratic / quartic + exterior / quartic =
      (quadratic + exterior) / quartic by ring]
    have hq0 : quartic ≠ 0 := hquartic.ne'
    have ht0 : quadratic + quartic + exterior ≠ 0 := htotal.ne'
    field_simp
    nlinarith

/-- Abstract three-region selection: once both competing ratios vanish, the
normalized quartic contribution tends to one.  This packages the final purely
algebraic step while retaining all analytic hypotheses at the call site. -/
theorem tendsto_normalized_quartic_mass_one {quadratic quartic exterior : ℝ → ℝ}
    (hquadratic : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ quadratic epsilon)
    (hquartic : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 < quartic epsilon)
    (hexterior : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ exterior epsilon)
    (hquadratic_ratio : Tendsto (fun epsilon => quadratic epsilon / quartic epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hexterior_ratio : Tendsto (fun epsilon => exterior epsilon / quartic epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon => quartic epsilon /
      (quadratic epsilon + quartic epsilon + exterior epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hmajor : Tendsto (fun epsilon =>
      quadratic epsilon / quartic epsilon + exterior epsilon / quartic epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hquadratic_ratio.add hexterior_ratio
  have hdeficit : Tendsto (fun epsilon =>
      1 - quartic epsilon / (quadratic epsilon + quartic epsilon + exterior epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    · filter_upwards [hquadratic, hquartic, hexterior] with epsilon hq hk he
      exact (normalized_quartic_deficit_le hq hk he).1
    · filter_upwards [hquadratic, hquartic, hexterior] with epsilon hq hk he
      exact (normalized_quartic_deficit_le hq hk he).2
  have hselection :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 1)).sub hdeficit
  simpa using hselection

end
end VPSP.P2ThreeRegionSelection

#print axioms VPSP.P2ThreeRegionSelection.quadratic_over_quartic_le
#print axioms VPSP.P2ThreeRegionSelection.tendsto_quadratic_over_quartic_zero
#print axioms VPSP.P2ThreeRegionSelection.tendsto_exterior_over_quartic_zero
#print axioms VPSP.P2ThreeRegionSelection.normalized_quartic_deficit_le
#print axioms VPSP.P2ThreeRegionSelection.tendsto_normalized_quartic_mass_one
