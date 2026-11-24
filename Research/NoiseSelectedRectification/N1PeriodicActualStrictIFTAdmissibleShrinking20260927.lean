import Research.NoiseSelectedRectification.N1PeriodicFiniteWindowActualCertificate20260927

/-! Shrinking *admissible witnesses* for the actual periodic strict-IFT data.
The witnesses below are subsets of Mathlib's chosen source, not an assertion
that Mathlib's chosen source itself shrinks. -/

namespace VPSP.N1PeriodicActualStrictIFTAdmissibleShrinking20260927

open Set Metric
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.N2PeriodicSelectedStrictIFTSource20260927

noncomputable section

/-- A smaller witness inside the literal chosen strict-IFT source at `base`. -/
def shrunkActualIFTWitness (base : Plane) (r : ℝ) : Set Plane :=
  Classical.choose
    (periodicSelectedImplicitData base).hasStrictFDerivAt.approximates_deriv_on_open_nhds ∩
    Metric.ball base r

/-- Intersecting the chosen source with an arbitrary positive ball preserves
the exact approximation property for the actual periodic coordinate map and
its actual derivative. -/
theorem shrunkActualIFTWitness_valid (base : Plane) (r : ℝ) (hr : 0 < r) :
    let d := periodicSelectedImplicitData base
    let s := shrunkActualIFTWitness base r
    s ⊆ Classical.choose d.hasStrictFDerivAt.approximates_deriv_on_open_nhds ∧
    s ⊆ Metric.ball base r ∧
    base ∈ s ∧ IsOpen s ∧
    ∃ c : NNReal,
      ApproximatesLinearOn d.prodFun (fderiv ℝ d.prodFun base) s c := by
  dsimp only
  let d := periodicSelectedImplicitData base
  let U := Classical.choose d.hasStrictFDerivAt.approximates_deriv_on_open_nhds
  have hspec := Classical.choose_spec d.hasStrictFDerivAt.approximates_deriv_on_open_nhds
  have hderiv : fderiv ℝ d.prodFun base =
      (d.leftDeriv.equivProdOfSurjectiveOfIsCompl d.rightDeriv
        d.range_leftDeriv d.range_rightDeriv d.isCompl_ker : Plane →L[ℝ] _) := by
    simpa only [show d.pt = base by rfl] using d.hasStrictFDerivAt.hasFDerivAt.fderiv
  refine ⟨Set.inter_subset_left, Set.inter_subset_right, ?_, ?_, ?_⟩
  · exact ⟨hspec.1, Metric.mem_ball_self hr⟩
  · exact hspec.2.1.inter Metric.isOpen_ball
  · let e := d.leftDeriv.equivProdOfSurjectiveOfIsCompl d.rightDeriv
      d.range_leftDeriv d.range_rightDeriv d.isCompl_ker
    let c : NNReal := ‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2
    refine ⟨c, ?_⟩
    rw [hderiv]
    exact hspec.2.2.mono_set Set.inter_subset_left

/-- At every positive two-shift of a genuine sheet centre, the actual
strict-IFT data admit an approximating source within a radius tending to
zero. This concerns possible witnesses, while `Classical.choose` may select
larger sets. -/
theorem actual_periodic_ift_data_admit_shrinking_orbit_witnesses (s : ℝ) :
    ∀ n : ℕ,
      let base := pairToPlane (s + 2 * (n : ℝ), 0)
      let d := periodicSelectedImplicitData base
      let U := shrunkActualIFTWitness base (1 / ((n : ℝ) + 1))
      base ∈ U ∧ IsOpen U ∧
      U ⊆ Classical.choose d.hasStrictFDerivAt.approximates_deriv_on_open_nhds ∧
      U ⊆ Metric.ball base (1 / ((n : ℝ) + 1)) ∧
      ∃ c : NNReal,
        ApproximatesLinearOn d.prodFun (fderiv ℝ d.prodFun base) U c := by
  intro n
  have h := shrunkActualIFTWitness_valid
    (pairToPlane (s + 2 * (n : ℝ), 0)) (1 / ((n : ℝ) + 1)) (by positivity)
  exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2⟩

/-- This particular admissible witness family for the actual periodic data
has no uniform inner ball. The assertion is deliberately about the shrunk
witnesses, not about Mathlib's larger chosen sources. -/
theorem actual_periodic_shrunk_witnesses_have_no_uniform_ball
    (s r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ,
      ¬ Metric.ball (pairToPlane (s + 2 * (n : ℝ), 0)) r ⊆
        shrunkActualIFTWitness (pairToPlane (s + 2 * (n : ℝ), 0))
          (1 / ((n : ℝ) + 1)) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 2)
  let base := pairToPlane (s + 2 * (n : ℝ), 0)
  let v := pairToPlane (0, r / 2)
  let p := base + v
  have hvnorm : ‖v‖ = r / 2 := by
    have hsq := norm_sq_pairToPlane 0 (r / 2)
    dsimp [v]
    nlinarith [norm_nonneg (pairToPlane (0, r / 2))]
  have hdist : dist p base = r / 2 := by
    dsimp [p]
    rw [dist_eq_norm]
    have hsub : base + v - base = v := by abel
    rw [hsub, hvnorm]
  refine ⟨n, ?_⟩
  intro hsubset
  have hp : p ∈ Metric.ball base r := by
    rw [Metric.mem_ball, hdist]
    linarith
  have hpSmall :=
    (actual_periodic_ift_data_admit_shrinking_orbit_witnesses s n).2.2.2.1
      (hsubset hp)
  change dist p base < 1 / ((n : ℝ) + 1) at hpSmall
  rw [hdist] at hpSmall
  exact (not_lt_of_ge hn.le) hpSmall

end
end VPSP.N1PeriodicActualStrictIFTAdmissibleShrinking20260927

#print axioms VPSP.N1PeriodicActualStrictIFTAdmissibleShrinking20260927.shrunkActualIFTWitness_valid
#print axioms VPSP.N1PeriodicActualStrictIFTAdmissibleShrinking20260927.actual_periodic_ift_data_admit_shrinking_orbit_witnesses
#print axioms VPSP.N1PeriodicActualStrictIFTAdmissibleShrinking20260927.actual_periodic_shrunk_witnesses_have_no_uniform_ball
