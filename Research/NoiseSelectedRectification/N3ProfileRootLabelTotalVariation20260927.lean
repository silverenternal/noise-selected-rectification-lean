import Research.NoiseSelectedRectification.N3ProfileRootUnionConditionalAtomicLaw20260927

/-! ℓ¹ convergence of the actual physical root-label conditional masses. -/

namespace VPSP.N3ProfileRootLabelTotalVariation20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N3ProfileRootUnionConditionalAtomicLaw20260927
open VPSP.N2ProfileClassIsolatedPhysicalCOV20260927
open VPSP.N2ProfileClassIsolatedAtoms20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

theorem normalizedSeries_l1_tendsto
    {ι : Type*} [Countable ι]
    (x : ℝ → ι → ℝ) (a M : ι → ℝ)
    (hM : Summable M) (ha : Summable a)
    (ha_nonneg : ∀ i, 0 ≤ a i)
    (hA : 0 < ∑' i, a i)
    (hpoint : ∀ i, Tendsto (fun ε : ℝ => x ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 (a i)))
    (hdom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      0 ≤ x ε i ∧ x ε i ≤ M i)
    (hsum : Tendsto (fun ε : ℝ => ∑' i, x ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' i, a i))) :
    Tendsto (fun ε : ℝ => ∑' i : ι,
      |x ε i / (∑' j, x ε j) - a i / (∑' j, a j)|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let A := ∑' i : ι, a i
  let S := fun ε : ℝ => ∑' i : ι, x ε i
  have hhalf : 0 < A / 2 := by dsimp [A]; linarith
  have hSlower : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), A / 2 < S ε := by
    have hAL : A / 2 < A := by dsimp [A]; linarith [hA]
    exact hsum.eventually (isOpen_Ioi.mem_nhds hAL)
  let D : ι → ℝ := fun i => 2 * M i / A + a i / A
  have hD : Summable D := by
    dsimp [D]
    exact ((hM.mul_left (2 / A)).congr (by intro i; ring)).add (ha.mul_right A⁻¹)
  have hpointError (i : ι) : Tendsto (fun ε : ℝ =>
      |x ε i / S ε - a i / A|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hquot := (hpoint i).div hsum (ne_of_gt hA)
    have hsub : Tendsto (fun ε : ℝ => x ε i / S ε - a i / A)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [A, S] using hquot.sub_const (a i / A)
    have habs := (continuous_abs.continuousAt.tendsto (x := (0 : ℝ))).comp hsub
    simpa [Function.comp_def] using habs
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖|x ε i / S ε - a i / A|‖ ≤ D i := by
    filter_upwards [hSlower, hdom] with ε hS hx
    intro i
    have hSpos : 0 < S ε := lt_trans hhalf hS
    have hxpos : 0 ≤ x ε i := (hx i).1
    have hMpos : 0 ≤ M i := hxpos.trans (hx i).2
    have hap : 0 ≤ a i / A := div_nonneg (ha_nonneg i) hA.le
    have hxp : 0 ≤ x ε i / S ε := div_nonneg hxpos hSpos.le
    have hfirst : x ε i / S ε ≤ 2 * M i / A := by
      have h1 := div_le_div_of_nonneg_right (hx i).2 hSpos.le
      have h2 : M i / S ε ≤ M i / (A / 2) :=
        div_le_div_of_nonneg_left hMpos hhalf hS.le
      calc
        x ε i / S ε ≤ M i / S ε := h1
        _ ≤ M i / (A / 2) := h2
        _ = 2 * M i / A := by field_simp [ne_of_gt hA]
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have htri : |x ε i / S ε - a i / A| ≤
        |x ε i / S ε| + |a i / A| := by
      simpa [sub_eq_add_neg] using abs_add_le (x ε i / S ε) (-(a i / A))
    rw [abs_of_nonneg hxp, abs_of_nonneg hap] at htri
    exact htri.trans (by dsimp [D]; linarith [hfirst])
  have hlimit := tendsto_tsum_of_dominated_convergence hD hpointError hbound
  simpa [A, S, D] using hlimit

def physicalRootLabelConditionalWeight (profile : PeriodicSimpleRootProfile)
    (ρ ε : ℝ) (i : RootLabel profile) : ℝ :=
  (∫ z in rootBoxFamily profile ρ i,
    profilePhysicalDensity profile ε z ∂volume) /
      rootUnionPhysicalMass profile ρ ε

theorem physicalRootLabelConditionalWeight_eq_scaled
    (profile : PeriodicSimpleRootProfile)
    {ρ σ δ c ε : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hρδ : ρ < δ) (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hρsep : 2 * ρ ≤ σ)
    (hsep : ∀ a b : ℝ, a ∈ profile.repeatedRoots → b ∈ profile.repeatedRoots →
      a ≠ b → σ ≤ |a - b|)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|)
    (i : RootLabel profile)
    (hS : (∑' j : RootLabel profile,
      isolatedScaledCellMass profile ρ ε j) ≠ 0) :
    physicalRootLabelConditionalWeight profile ρ ε i =
      isolatedScaledCellMass profile ρ ε i /
        (∑' j : RootLabel profile,
          isolatedScaledCellMass profile ρ ε j) := by
  have hcell : (∫ z in rootBoxFamily profile ρ i,
      profilePhysicalDensity profile ε z ∂volume) =
      ε ^ 2 * isolatedScaledCellMass profile ρ ε i := by
    simpa [rootBoxFamily, isolatedScaledCellMass, mul_assoc] using
      physicalRootBox_mass_eq_scaled profile
        (profile.periodicRootPoint_is_root i.1.2 i.2) hε (δ := ρ)
  have hunion : rootUnionPhysicalMass profile ρ ε =
      ε ^ 2 * ∑' j : RootLabel profile,
        isolatedScaledCellMass profile ρ ε j := by
    exact physicalRootUnion_mass_eq_scaledSeries profile hε hρ hρδ
      hρhalf hc hρsep hsep hcoercive
  unfold physicalRootLabelConditionalWeight
  rw [hcell, hunion]
  field_simp [ne_of_gt hε, hS]

theorem physicalRootLabel_l1_limit_of_commonRadius
    (profile : PeriodicSimpleRootProfile)
    {ρ σ δ c : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hρsep : 2 * ρ ≤ σ)
    (hsep : ∀ a b : ℝ, a ∈ profile.repeatedRoots → b ∈ profile.repeatedRoots →
      a ≠ b → σ ≤ |a - b|)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|) :
    Tendsto (fun ε : ℝ => ∑' i : RootLabel profile,
      |physicalRootLabelConditionalWeight profile ρ ε i -
        rootAtomicWeight profile i|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsum := isolatedScaledCellMass_tsum_tendsto profile
    hρ hρδ hρhalf hc hcoercive
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i : RootLabel profile,
      0 ≤ isolatedScaledCellMass profile ρ ε i ∧
        isolatedScaledCellMass profile ρ ε i ≤ isolatedCellMajorant profile ρ c i := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro i
    exact ⟨isolatedScaledCellMass_nonneg profile ρ ε i,
      isolatedScaledCellMass_le_majorant profile hε hρ hρδ hρhalf hc hcoercive i⟩
  have hseries := normalizedSeries_l1_tendsto
    (isolatedScaledCellMass profile ρ)
    (isolatedCellCoefficient profile)
    (isolatedCellMajorant profile ρ c)
    (summable_isolatedCellMajorant profile ρ c)
    (summable_isolatedCellCoefficient profile)
    (fun i => (isolatedCellCoefficient_pos profile i).le)
    (isolatedTotalCoefficient_pos profile)
    (isolatedScaledCellMass_tendsto profile hρ hρδ hρhalf hc hcoercive)
    hdom hsum
  have hA := isolatedTotalCoefficient_pos profile
  have hSpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < ∑' j : RootLabel profile,
        isolatedScaledCellMass profile ρ ε j :=
    hsum.eventually (isOpen_Ioi.mem_nhds hA)
  have heq : (fun ε : ℝ => ∑' i : RootLabel profile,
      |physicalRootLabelConditionalWeight profile ρ ε i -
        rootAtomicWeight profile i|) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => ∑' i : RootLabel profile,
        |isolatedScaledCellMass profile ρ ε i /
            (∑' j : RootLabel profile,
              isolatedScaledCellMass profile ρ ε j) -
          isolatedCellCoefficient profile i /
            (∑' j : RootLabel profile,
              isolatedCellCoefficient profile j)|) := by
    filter_upwards [self_mem_nhdsWithin, hSpos] with ε hε hS
    apply tsum_congr
    intro i
    rw [physicalRootLabelConditionalWeight_eq_scaled profile hε hρ hρδ
      hρhalf hc hρsep hsep hcoercive i (ne_of_gt hS)]
    rfl
  exact hseries.congr' heq.symm

theorem exists_physicalRootLabel_l1_limit
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      Tendsto (fun ε : ℝ => ∑' i : RootLabel profile,
        |physicalRootLabelConditionalWeight profile ρ ε i -
          rootAtomicWeight profile i|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨ρ, σ, δ, c, hρ, _hσ, _hδ, hc, _hρthird, hρδ,
    hρquarter, hρsep, hsep, hcoercive⟩ := exists_common_root_box_radius profile
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  exact ⟨ρ, hρ, hρquarter,
    physicalRootLabel_l1_limit_of_commonRadius profile
      hρ hρδ hρhalf hc hρsep hsep hcoercive⟩

/-- The atomic BL law and label-level ℓ¹ convergence hold for one and the
same physical root-box union. -/
theorem exists_joint_rootUnion_atomicBL_and_l1
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      (∀ test : ℝ × ℝ → ℝ,
        VPSP.P1StratifiedTaggedPosteriorLaw.IsUnitBoundedLipschitz test →
        Tendsto (fun ε : ℝ => rootUnionConditionalExpectation profile test ρ ε)
          (𝓝[>] (0 : ℝ))
          (𝓝 ((∑' i : RootLabel profile,
            isolatedCellCoefficient profile i *
              test (profile.periodicRootPoint i.1.1 i.2, 1)) /
            (∑' i : RootLabel profile, isolatedCellCoefficient profile i)))) ∧
      Tendsto (fun ε : ℝ => ∑' i : RootLabel profile,
        |physicalRootLabelConditionalWeight profile ρ ε i -
          rootAtomicWeight profile i|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨ρ, σ, δ, c, hρ, _hσ, _hδ, hc, _hρthird, hρδ,
    hρquarter, hρsep, hsep, hcoercive⟩ := exists_common_root_box_radius profile
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  refine ⟨ρ, hρ, hρquarter, ?_, ?_⟩
  · intro test htest
    exact rootUnionConditionalExpectation_limit_of_commonRadius profile
      htest.2.continuous htest.1 hρ hρδ hρhalf hc hρsep hsep hcoercive
  · exact physicalRootLabel_l1_limit_of_commonRadius profile
      hρ hρδ hρhalf hc hρsep hsep hcoercive

#print axioms VPSP.N3ProfileRootLabelTotalVariation20260927.exists_physicalRootLabel_l1_limit
#print axioms VPSP.N3ProfileRootLabelTotalVariation20260927.exists_joint_rootUnion_atomicBL_and_l1

end
end VPSP.N3ProfileRootLabelTotalVariation20260927
