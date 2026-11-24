import Research.NoiseSelectedRectification.P2N3PhysicalRemainderBoundCaller20260926

/-!
# N3 selected-region evidence floor from a full floor and a vanishing remainder

A purely measure-theoretic adapter: if a nonnegative integrand has a full-set
`c ε^q` lower floor and the complementary rescaled integral tends to zero,
then the selected set inherits a positive half-floor.  No allocation geometry
or physical-cell identification is inferred.
-/
namespace VPSP.N3SelectedRegionEvidenceFloorFromRemainder20260926

open Filter MeasureTheory Set Topology

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem eventually_setIntegral_floor_of_full_floor_and_remainder
    (A : Set α) (f : ℝ → α → ℝ) (q : ℕ) (c : ℝ)
    (hA : MeasurableSet A)
    (hfull_int : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Integrable (f ε) μ)
    (hfull_nonneg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x, 0 ≤ f ε x)
    (hfull_floor : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      c * ε ^ q ≤ ∫ x, f ε x ∂μ)
    (hrem : Tendsto (fun ε : ℝ =>
      (∫ x in Aᶜ, f ε x ∂μ) / ε ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (c / 2) * ε ^ q ≤ ∫ x in A, f ε x ∂μ := by
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in Aᶜ, f ε x ∂μ) / ε ^ q < c / 2 := by
    have hd := (Metric.tendsto_nhds.mp hrem) (c / 2) (by linarith)
    filter_upwards [hd, self_mem_nhdsWithin] with ε hε hpos
    have hpos' : 0 < ε := hpos
    have hp : 0 < ε ^ q := pow_pos hpos' q
    have habs : |(∫ x in Aᶜ, f ε x ∂μ) / ε ^ q| < c / 2 := by
      rw [abs_div, abs_of_pos hp]
      simpa [abs_of_pos hpos'] using hε
    exact (abs_lt.mp habs).2
  filter_upwards [hfull_int, hfull_nonneg, hfull_floor, hsmall,
      self_mem_nhdsWithin] with ε hInt hnonneg hfloor hrem_lt hε
  have hpow : 0 < ε ^ q := pow_pos hε q
  have hrem_le : (∫ x in Aᶜ, f ε x ∂μ) ≤ (c / 2) * ε ^ q := by
    have := (div_lt_iff₀ hpow).mp hrem_lt
    nlinarith
  have hsplit : (∫ x, f ε x ∂μ) =
      (∫ x in A, f ε x ∂μ) + (∫ x in Aᶜ, f ε x ∂μ) := by
    exact (integral_add_compl hA hInt).symm
  rw [hsplit] at hfloor
  have hA_nonneg : 0 ≤ ∫ x in A, f ε x ∂μ := by
    exact integral_nonneg_of_ae
      (ae_restrict_of_ae (ae_of_all μ hnonneg))
  linarith

end
end VPSP.N3SelectedRegionEvidenceFloorFromRemainder20260926

#print axioms VPSP.N3SelectedRegionEvidenceFloorFromRemainder20260926.eventually_setIntegral_floor_of_full_floor_and_remainder
