import Research.NoiseSelectedRectification.N2ProfileClassIsolatedPhysicalCOV20260927
import Research.NoiseSelectedRectification.N2ProfileRootBoxCountableReassembly20260927
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail

/-! Countable isolated-cell asymptotics for the periodic profile class. -/

namespace VPSP.N2ProfileClassIsolatedSeries20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.N2ProfileClassIsolatedAtoms20260927
open VPSP.N2ProfileClassIsolatedPhysicalCOV20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.P1TwoNormalGaussianMass
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P1PeriodicMixedCodimensionGaussianTail

noncomputable section

def isolatedCellCoefficient (profile : PeriodicSimpleRootProfile)
    (i : RootLabel profile) : ℝ :=
  Real.exp (-((profile.periodicRootPoint i.1.1 i.2) ^ 2 + 1) / 2) /
    |deriv profile.g i.1.1|

def isolatedScaledCellMass (profile : PeriodicSimpleRootProfile)
    (ρ ε : ℝ) (i : RootLabel profile) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, isolatedScaledDensity profile
      (profile.periodicRootPoint i.1.1 i.2) ρ ε p ∂volume

def isolatedNormalMajorantIntegral (ρ c : ℝ) : ℝ :=
  Real.sqrt (Real.pi / ((1 - ρ) ^ 2 * c ^ 2 / 2)) *
    Real.sqrt (Real.pi / ((1 - ρ) ^ 2 / 2))

def isolatedCellMajorant (profile : PeriodicSimpleRootProfile)
    (ρ c : ℝ) (i : RootLabel profile) : ℝ :=
  (standardGaussianNormalizingConstant 2 * isolatedNormalMajorantIntegral ρ c) *
    Real.exp (ρ ^ 2 / 2 - (profile.periodicRootPoint i.1.1 i.2) ^ 2 / 4)

theorem summable_isolatedCellMajorant (profile : PeriodicSimpleRootProfile)
    (ρ c : ℝ) : Summable (isolatedCellMajorant profile ρ c) := by
  exact (summable_all_periodicRoot_prior_majorant profile ρ).mul_left _

theorem common_radius_energy_lower (profile : PeriodicSimpleRootProfile)
    {ρ δ c : ℝ} (hρδ : ρ < δ) (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|)
    (i : RootLabel profile) (u v : ℝ) (hu : |u| < ρ) (hv : |v| < ρ) :
    (1 - ρ) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) ≤
      profile.energy (isolatedTubeCoordinate
        (profile.periodicRootPoint i.1.1 i.2) u v) := by
  exact profile.periodic_root_energy_lower_of_local_coercivity i.1.2 i.2
    hc.le hρhalf hv.le (hcoercive i.1.1 i.1.2 i.2 u (hu.trans hρδ))

theorem isolatedScaledCellMass_tendsto (profile : PeriodicSimpleRootProfile)
    {ρ δ c : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ) (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|)
    (i : RootLabel profile) :
    Tendsto (fun ε : ℝ => isolatedScaledCellMass profile ρ ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedCellCoefficient profile i)) := by
  have ha := profile.periodicRootPoint_is_root i.1.2 i.2
  have h := normalized_isolatedScaledDensity_integral_tendsto profile ha hρ hρhalf hc
    (common_radius_energy_lower profile hρδ hρhalf hc hcoercive i)
  simpa [isolatedScaledCellMass, isolatedCellCoefficient,
    deriv_periodicRootPoint] using h

theorem isolatedScaledCellMass_nonneg (profile : PeriodicSimpleRootProfile)
    (ρ ε : ℝ) (i : RootLabel profile) :
    0 ≤ isolatedScaledCellMass profile ρ ε i := by
  unfold isolatedScaledCellMass
  apply mul_nonneg (standardGaussianNormalizingConstant_pos 2).le
  apply integral_nonneg
  intro p
  unfold isolatedScaledDensity isolatedScaledKernel
  by_cases hp : p ∈ isolatedScaledWindow ρ ε
  · rw [Set.indicator_of_mem hp]
    exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  · simp [Set.indicator_of_notMem hp]

theorem isolatedScaledCellMass_le_majorant
    (profile : PeriodicSimpleRootProfile) {ρ δ c ε : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|)
    (i : RootLabel profile) :
    isolatedScaledCellMass profile ρ ε i ≤ isolatedCellMajorant profile ρ c i := by
  let a := profile.periodicRootPoint i.1.1 i.2
  have ha : profile.g a = 0 := profile.periodicRootPoint_is_root i.1.2 i.2
  have hbound : (∫ p : ℝ × ℝ,
      isolatedScaledDensity profile a ρ ε p ∂volume) ≤
      ∫ p : ℝ × ℝ,
        Real.exp (ρ ^ 2 / 2 - a ^ 2 / 4) *
          Real.exp (-((1 - ρ) ^ 2 * (c ^ 2 * p.1 ^ 2 + p.2 ^ 2)) / 2)
        ∂volume := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun p => by
        unfold isolatedScaledDensity isolatedScaledKernel
        by_cases hp : p ∈ isolatedScaledWindow ρ ε
        · rw [Set.indicator_of_mem hp]
          exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
        · simp [Set.indicator_of_notMem hp]
    · exact integrable_isolated_majorant hρhalf hc
    · exact Filter.Eventually.of_forall fun p => by
        by_cases hp : p ∈ isolatedScaledWindow ρ ε
        · simpa [isolatedScaledDensity, Set.indicator_of_mem hp] using
            isolatedScaledKernel_le_majorant profile ha hε hρ
              (common_radius_energy_lower profile hρδ hρhalf hc hcoercive i) hp.1 hp.2
        · simp [isolatedScaledDensity, Set.indicator_of_notMem hp]
          positivity
  have hintegral :
      (∫ p : ℝ × ℝ,
        Real.exp (ρ ^ 2 / 2 - a ^ 2 / 4) *
          Real.exp (-((1 - ρ) ^ 2 * (c ^ 2 * p.1 ^ 2 + p.2 ^ 2)) / 2) ∂volume) =
      Real.exp (ρ ^ 2 / 2 - a ^ 2 / 4) * isolatedNormalMajorantIntegral ρ c := by
    rw [integral_const_mul]
    have hfun : (fun p : ℝ × ℝ =>
        Real.exp (-((1 - ρ) ^ 2 * (c ^ 2 * p.1 ^ 2 + p.2 ^ 2)) / 2)) =
        twoNormalGaussianProfile ((1 - ρ) ^ 2 * c ^ 2 / 2)
          ((1 - ρ) ^ 2 / 2) := by
      funext p
      unfold twoNormalGaussianProfile
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfun, integral_twoNormalGaussianProfile]
    rfl
  unfold isolatedScaledCellMass isolatedCellMajorant
  have hmul := mul_le_mul_of_nonneg_left hbound
    (standardGaussianNormalizingConstant_pos 2).le
  rw [hintegral] at hmul
  simpa [a, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- Uniform Gaussian domination commutes the per-root limit with the
countable sum over all physical roots. -/
theorem isolatedScaledCellMass_tsum_tendsto
    (profile : PeriodicSimpleRootProfile) {ρ δ c : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ < δ) (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|) :
    Tendsto (fun ε : ℝ => ∑' i : RootLabel profile,
      isolatedScaledCellMass profile ρ ε i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i : RootLabel profile, isolatedCellCoefficient profile i)) := by
  apply tendsto_tsum_of_dominated_convergence
    (summable_isolatedCellMajorant profile ρ c)
    (isolatedScaledCellMass_tendsto profile hρ hρδ hρhalf hc hcoercive)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  intro i
  rw [Real.norm_eq_abs,
    abs_of_nonneg (isolatedScaledCellMass_nonneg profile ρ ε i)]
  exact isolatedScaledCellMass_le_majorant profile hε hρ hρδ hρhalf hc hcoercive i

theorem integrable_profilePhysicalDensity (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) : Integrable (profilePhysicalDensity profile ε) volume := by
  have hprior : Integrable (fun z : ℝ × ℝ =>
      standardGaussianNormalizingConstant 2 *
        Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2)) volume := by
    simpa [periodicGaussianPrior] using
      (integrable_periodicGaussianPrior.const_mul
        (standardGaussianNormalizingConstant 2))
  have hcont : Continuous (profilePhysicalDensity profile ε) := by
    unfold profilePhysicalDensity PeriodicSimpleRootProfile.energy
      PeriodicSimpleRootProfile.forward
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  refine hprior.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · unfold profilePhysicalDensity
    have henergy : 0 ≤ profile.energy z := by
      unfold PeriodicSimpleRootProfile.energy
      positivity
    have hlik : Real.exp (-profile.energy z / (2 * ε ^ 2)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr henergy) (by positivity)
    exact mul_le_of_le_one_right
      (mul_nonneg (standardGaussianNormalizingConstant_pos 2).le (Real.exp_nonneg _))
      hlik
  · unfold profilePhysicalDensity
    exact mul_nonneg
      (mul_nonneg (standardGaussianNormalizingConstant_pos 2).le (Real.exp_nonneg _))
      (Real.exp_nonneg _)

/-- The exact physical union mass is the epsilon-squared rescaled series,
provided the common root boxes are separated. -/
theorem physicalRootUnion_mass_eq_scaledSeries
    (profile : PeriodicSimpleRootProfile) {ρ σ δ c ε : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hρδ : ρ < δ) (hρhalf : ρ ≤ 1 / 2)
    (hc : 0 < c) (hρsep : 2 * ρ ≤ σ)
    (hsep : ∀ a b : ℝ, a ∈ profile.repeatedRoots → b ∈ profile.repeatedRoots →
      a ≠ b → σ ≤ |a - b|)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|) :
    (∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
      profilePhysicalDensity profile ε z ∂volume) =
        ε ^ 2 * ∑' i : RootLabel profile, isolatedScaledCellMass profile ρ ε i := by
  have hhas := hasSum_integral_rootBoxFamily profile hρsep hsep
    (integrable_profilePhysicalDensity profile ε)
  have hseries : Summable (isolatedScaledCellMass profile ρ ε) := by
    apply (summable_isolatedCellMajorant profile ρ c).of_nonneg_of_le
      (isolatedScaledCellMass_nonneg profile ρ ε)
    exact isolatedScaledCellMass_le_majorant profile hε hρ hρδ hρhalf hc hcoercive
  have hcell (i : RootLabel profile) :
      (∫ z in rootBoxFamily profile ρ i,
        profilePhysicalDensity profile ε z ∂volume) =
        ε ^ 2 * isolatedScaledCellMass profile ρ ε i := by
    simpa [rootBoxFamily, isolatedScaledCellMass, mul_assoc] using
      physicalRootBox_mass_eq_scaled profile
        (profile.periodicRootPoint_is_root i.1.2 i.2) hε
  calc
    (∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
      profilePhysicalDensity profile ε z ∂volume) =
        ∑' i : RootLabel profile,
          ∫ z in rootBoxFamily profile ρ i,
            profilePhysicalDensity profile ε z ∂volume := hhas.tsum_eq.symm
    _ = ∑' i : RootLabel profile,
          ε ^ 2 * isolatedScaledCellMass profile ρ ε i := by
      apply tsum_congr
      exact hcell
    _ = ε ^ 2 * ∑' i : RootLabel profile,
          isolatedScaledCellMass profile ρ ε i := hseries.tsum_mul_left _

/-- Class-level physical isolated-union asymptotic, with its common
nonoverlapping box radius derived entirely from the periodic profile.
The coefficient uses each root's own position and transverse derivative. -/
theorem exists_physicalRootUnion_secondOrder_limit
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      Tendsto (fun ε : ℝ =>
        (∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
          profilePhysicalDensity profile ε z ∂volume) / ε ^ 2)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' i : RootLabel profile, isolatedCellCoefficient profile i)) := by
  obtain ⟨ρ, σ, δ, c, hρ, _hσ, _hδ, hc, _hρthird, hρδ,
    hρquarter, hρsep, hsep, hcoercive⟩ := exists_common_root_box_radius profile
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  refine ⟨ρ, hρ, hρquarter, ?_⟩
  have hseries := isolatedScaledCellMass_tsum_tendsto profile hρ hρδ hρhalf hc hcoercive
  have hfun : (fun ε : ℝ =>
      (∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
        profilePhysicalDensity profile ε z ∂volume) / ε ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => ∑' i : RootLabel profile, isolatedScaledCellMass profile ρ ε i) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    rw [physicalRootUnion_mass_eq_scaledSeries profile hε hρ hρδ hρhalf hc
      hρsep hsep hcoercive]
    field_simp [ne_of_gt hε]
  exact hseries.congr' hfun.symm

#print axioms VPSP.N2ProfileClassIsolatedSeries20260927.exists_physicalRootUnion_secondOrder_limit

end
end VPSP.N2ProfileClassIsolatedSeries20260927
