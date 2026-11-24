import Research.NoiseSelectedRectification.P2TwoContactGaussianCutoffLower
import Research.NoiseSelectedRectification.P2ThreeRegionSelection
import Research.NoiseSelectedRectification.P1EnergyGapComplement

/-!
# Exterior suppression relative to a quartic contact

The exterior of the two-contact model has a fixed energy gap, whereas the
quartic contact has a positive `epsilon^(1/4)` Gaussian-prior contribution.
This file proves their ratio tends to zero.  It is deliberately a local
three-region ingredient: it does not assert that the displayed pieces form a
global posterior decomposition.
-/

namespace VPSP.P2TwoContactExteriorRatio

open MeasureTheory Set Filter Topology

noncomputable section

open VPSP.P1EnergyGapComplement
open VPSP.P2TwoContactLocalization
open VPSP.P2TwoContactGaussianCutoffLower
open VPSP.P2ThreeRegionSelection

def exteriorEvidence (epsilon : ℝ) : ℝ :=
  ∫ x : ℝ in (Icc (-(1 / 3 : ℝ)) (1 / 3) ∪ Icc (2 / 3 : ℝ) (4 / 3))ᶜ,
    ProbabilityTheory.gaussianPDFReal 0 1 x * twoContactLikelihood epsilon x

def quarticCutoffEvidence (epsilon : ℝ) : ℝ :=
  ∫ x : ℝ in Icc (2 / 3 : ℝ) (4 / 3),
    ProbabilityTheory.gaussianPDFReal 0 1 x * twoContactLikelihood epsilon x

def quarticFloor : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(8 / 9 : ℝ)) *
    (2 * Real.exp (-(256 / 81 : ℝ) / 2))

theorem quarticFloor_pos : 0 < quarticFloor := by
  unfold quarticFloor
  positivity

/-- A Gaussian energy gap is negligible even after division by the fractional
power carried by a quartic contact. -/
theorem tendsto_exterior_envelope_div_quartic_scale_zero {delta : ℝ}
    (hdelta : 0 < delta) :
    Tendsto (fun epsilon : ℝ =>
      Real.exp (-delta / (2 * epsilon ^ 2)) / epsilon ^ ((4 : ℝ)⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htail := rescaled_energyGap_tail_tendsto_zero hdelta 1
  have hpositive : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 < epsilon := self_mem_nhdsWithin
  have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon ≤ 1 := by
    exact mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
      fun x h => by
        change x ≤ 1
        exact h.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
  · filter_upwards [hpositive] with epsilon hepsilon
    exact div_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hepsilon.le _)
  · filter_upwards [hpositive, hsmall] with epsilon hepsilon hsmall
    have hden : epsilon ≤ epsilon ^ ((4 : ℝ)⁻¹) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hepsilon hsmall (by norm_num : (4 : ℝ)⁻¹ ≤ 1)
    have hnum : 0 ≤ Real.exp (-delta / (2 * epsilon ^ 2)) := Real.exp_nonneg _
    simpa using (div_le_div_of_nonneg_left hnum hepsilon hden)

theorem tendsto_exterior_envelope_div_quartic_floor_zero :
    Tendsto (fun epsilon : ℝ =>
      Real.exp (-(1 / 531441 : ℝ) / (2 * epsilon ^ 2)) /
        (quarticFloor * epsilon ^ ((4 : ℝ)⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbase := tendsto_exterior_envelope_div_quartic_scale_zero (by norm_num : (0 : ℝ) < 1 / 531441)
  have hscaled := hbase.const_mul quarticFloor⁻¹
  convert hscaled using 1
  · ext epsilon
    by_cases hzero : epsilon = 0
    · simp [hzero]
    · field_simp [hzero, quarticFloor_pos.ne']
  · simp

/-- The actual fixed-Gaussian exterior evidence is negligible relative to the
actual quartic cutoff evidence. -/
theorem tendsto_exteriorEvidence_div_quarticCutoffEvidence_zero :
    Tendsto (fun epsilon : ℝ => exteriorEvidence epsilon / quarticCutoffEvidence epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_exterior_over_quartic_zero (exterior := exteriorEvidence)
    (quartic := quarticCutoffEvidence)
    (envelope := fun epsilon => Real.exp (-(1 / 531441 : ℝ) / (2 * epsilon ^ 2))) quarticFloor_pos
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact setIntegral_nonneg (measurableSet_Icc.union measurableSet_Icc).compl fun x _ =>
      mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) (Real.exp_nonneg _)
  · filter_upwards with epsilon
    exact Real.exp_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact gaussian_prior_exterior_evidence_le hepsilon
  · have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon < 1 / 81 := by
      exact nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 81))
    filter_upwards [self_mem_nhdsWithin, hsmall] with epsilon hepsilon hsmall
    simpa [quarticFloor, quarticCutoffEvidence, mul_assoc] using
      gaussian_one_contact_cutoff_mass_lower hepsilon hsmall.le
  · simpa [quarticFloor, mul_assoc] using tendsto_exterior_envelope_div_quartic_floor_zero

end

end VPSP.P2TwoContactExteriorRatio

#print axioms VPSP.P2TwoContactExteriorRatio.tendsto_exterior_envelope_div_quartic_scale_zero
#print axioms VPSP.P2TwoContactExteriorRatio.tendsto_exteriorEvidence_div_quarticCutoffEvidence_zero
