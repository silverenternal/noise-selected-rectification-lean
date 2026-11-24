import Research.NoiseSelectedRectification.N3ProfileWeightedPhysicalTwoTerm20260927

/-! A test-independent `ℓ¹` limit for the true scaled physical root-cell
masses. This is the mass part of uniform bounded-Lipschitz first correction
on the root union. -/

namespace VPSP.N3ProfileRootUniformBLFirstCorrection20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N3ProfileRootUnionConditionalAtomicLaw20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927

noncomputable section

/-- The sum of errors in the actual scaled masses of *all* physical root
cells vanishes. The majorant is summable uniformly over root labels. -/
theorem isolatedScaledCellMass_l1_tendsto
    (profile : PeriodicSimpleRootProfile)
    {ρ δ c : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤
        |profile.g (profile.periodicRootPoint r n + u)|) :
    Tendsto (fun ε : ℝ => ∑' i : RootLabel profile,
      |isolatedScaledCellMass profile ρ ε i -
        isolatedCellCoefficient profile i|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hM : Summable (fun i : RootLabel profile =>
      isolatedCellMajorant profile ρ c i + isolatedCellCoefficient profile i) :=
    (summable_isolatedCellMajorant profile ρ c).add
      (summable_isolatedCellCoefficient profile)
  have hpoint (i : RootLabel profile) :
      Tendsto (fun ε : ℝ =>
        |isolatedScaledCellMass profile ρ ε i -
          isolatedCellCoefficient profile i|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (isolatedScaledCellMass_tendsto profile hρ hρδ hρhalf hc
      hcoercive i).sub_const (isolatedCellCoefficient profile i)
    have h0 : Tendsto (fun ε : ℝ =>
        isolatedScaledCellMass profile ρ ε i -
          isolatedCellCoefficient profile i)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using h
    have ha := (continuous_abs.continuousAt.tendsto (x := (0 : ℝ))).comp h0
    simpa [Function.comp_def] using ha
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i : RootLabel profile,
      ‖|isolatedScaledCellMass profile ρ ε i -
        isolatedCellCoefficient profile i|‖ ≤
        isolatedCellMajorant profile ρ c i +
          isolatedCellCoefficient profile i := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro i
    have hx := isolatedScaledCellMass_nonneg profile ρ ε i
    have hm := isolatedScaledCellMass_le_majorant profile hε hρ hρδ
      hρhalf hc hcoercive i
    have ha := (isolatedCellCoefficient_pos profile i).le
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    calc
      |isolatedScaledCellMass profile ρ ε i -
          isolatedCellCoefficient profile i| ≤
          isolatedScaledCellMass profile ρ ε i +
            isolatedCellCoefficient profile i := by
              simpa [abs_of_nonneg hx, abs_of_nonneg ha, sub_eq_add_neg]
                using (abs_add_le
                  (isolatedScaledCellMass profile ρ ε i)
                  (-isolatedCellCoefficient profile i))
      _ ≤ isolatedCellMajorant profile ρ c i +
          isolatedCellCoefficient profile i := by
            simpa only [add_comm] using
              (add_le_add_right hm (isolatedCellCoefficient profile i))
  simpa using tendsto_tsum_of_dominated_convergence hM hpoint hdom

/-- One common geometric radius gives the unnormalized `ℓ¹` mass limit. -/
theorem exists_isolatedScaledCellMass_l1_tendsto
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      Tendsto (fun ε : ℝ => ∑' i : RootLabel profile,
        |isolatedScaledCellMass profile ρ ε i -
          isolatedCellCoefficient profile i|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨ρ, σ, δ, c, hρ, _hσ, _hδ, hc, _hρthird, hρδ,
    hρquarter, hρsep, hsep, hcoercive⟩ :=
      exists_common_root_box_radius profile
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  exact ⟨ρ, hρ, hρquarter,
    isolatedScaledCellMass_l1_tendsto profile hρ hρδ hρhalf hc hcoercive⟩

/-- A bounded physical displacement observable for one root label. -/
def rootDisplacementTest (profile : PeriodicSimpleRootProfile)
    (i : RootLabel profile) (z : ℝ × ℝ) : ℝ :=
  min 1 (dist z (profile.periodicRootPoint i.1.1 i.2, 1))

theorem rootDisplacementTest_continuous
    (profile : PeriodicSimpleRootProfile) (i : RootLabel profile) :
    Continuous (rootDisplacementTest profile i) := by
  unfold rootDisplacementTest
  fun_prop

theorem rootDisplacementTest_bound
    (profile : PeriodicSimpleRootProfile) (i : RootLabel profile) (z : ℝ × ℝ) :
    ‖rootDisplacementTest profile i z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact min_le_left _ _
  · exact le_min (by norm_num) dist_nonneg

theorem rootDisplacementTest_at_root
    (profile : PeriodicSimpleRootProfile) (i : RootLabel profile) :
    rootDisplacementTest profile i
      (profile.periodicRootPoint i.1.1 i.2, 1) = 0 := by
  simp [rootDisplacementTest]

/-- The sum of all physical displacement observables tends to zero on the
scaled root boxes. This quantity is independent of an external test. -/
theorem rootDisplacementScaledSeries_tendsto_zero
    (profile : PeriodicSimpleRootProfile)
    {ρ δ c : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤
        |profile.g (profile.periodicRootPoint r n + u)|) :
    Tendsto (fun ε : ℝ => ∑' i : RootLabel profile,
      isolatedWeightedScaledCellMass profile
        (rootDisplacementTest profile i) ρ ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpoint (i : RootLabel profile) :
      Tendsto (fun ε : ℝ => isolatedWeightedScaledCellMass profile
        (rootDisplacementTest profile i) ρ ε i)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [rootDisplacementTest_at_root, mul_zero] using
      isolatedWeightedScaledCellMass_tendsto profile
        (rootDisplacementTest_continuous profile i)
        (rootDisplacementTest_bound profile i)
        hρ hρδ hρhalf hc hcoercive i
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i : RootLabel profile,
      ‖isolatedWeightedScaledCellMass profile
        (rootDisplacementTest profile i) ρ ε i‖ ≤
        isolatedCellMajorant profile ρ c i := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro i
    exact isolatedWeightedScaledCellMass_norm_le_majorant profile
      (rootDisplacementTest_continuous profile i)
      (rootDisplacementTest_bound profile i)
      hε hρ hρδ hρhalf hc hcoercive i
  simpa using tendsto_tsum_of_dominated_convergence
    (summable_isolatedCellMajorant profile ρ c) hpoint hdom

/-- One geometric radius supports both test-independent error limits. -/
theorem exists_rootMass_and_displacement_l1_limits
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      Tendsto (fun ε : ℝ => ∑' i : RootLabel profile,
        |isolatedScaledCellMass profile ρ ε i -
          isolatedCellCoefficient profile i|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => ∑' i : RootLabel profile,
        isolatedWeightedScaledCellMass profile
          (rootDisplacementTest profile i) ρ ε i)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨ρ, σ, δ, c, hρ, _hσ, _hδ, hc, _hρthird, hρδ,
    hρquarter, hρsep, hsep, hcoercive⟩ :=
      exists_common_root_box_radius profile
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  exact ⟨ρ, hρ, hρquarter,
    isolatedScaledCellMass_l1_tendsto profile hρ hρδ hρhalf hc hcoercive,
    rootDisplacementScaledSeries_tendsto_zero profile
      hρ hρδ hρhalf hc hcoercive⟩

#print axioms isolatedScaledCellMass_l1_tendsto
#print axioms exists_isolatedScaledCellMass_l1_tendsto
#print axioms rootDisplacementScaledSeries_tendsto_zero
#print axioms exists_rootMass_and_displacement_l1_limits

end
end VPSP.N3ProfileRootUniformBLFirstCorrection20260927
