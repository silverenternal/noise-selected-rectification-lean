import Research.NoiseSelectedRectification.N3ProfileClassPhysicalPosteriorBL20260927
import Research.NoiseSelectedRectification.N2ProfileClassIsolatedSeries20260927

/-! Conditional law on the literal physical root-box union of a periodic
simple-root profile. No canonical selected-cell identification is used. -/

namespace VPSP.N3ProfileRootUnionConditionalAtomicLaw20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.N2ProfileClassIsolatedAtoms20260927
open VPSP.N2ProfileClassIsolatedPhysicalCOV20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927

noncomputable section

def weightedIsolatedScaledDensity (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (a ρ ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  isolatedScaledDensity profile a ρ ε p * test (physicalRescaling a ε p)

theorem weightedIsolatedScaledDensity_tendsto
    (profile : PeriodicSimpleRootProfile) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => weightedIsolatedScaledDensity profile test a ρ ε p)
      (𝓝[>] (0 : ℝ))
      (𝓝 (isolatedLimitKernel profile a p * test (a, 1))) := by
  have hrescale : Tendsto (fun ε : ℝ => physicalRescaling a ε p)
      (𝓝[>] (0 : ℝ)) (𝓝 (a, 1)) := by
    have hc : ContinuousAt (fun ε : ℝ => physicalRescaling a ε p) 0 := by
      unfold physicalRescaling
      fun_prop
    simpa only [nhdsWithin, physicalRescaling, zero_mul, add_zero] using
      hc.tendsto.mono_left inf_le_left
  exact (isolatedScaledDensity_tendsto profile a hρ p).mul
    (htest.continuousAt.tendsto.comp hrescale)

theorem weightedIsolatedScaledDensity_integral_tendsto
    (profile : PeriodicSimpleRootProfile) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (hbound : ∀ z, ‖test z‖ ≤ 1)
    {a ρ c : ℝ} (ha : profile.g a = 0)
    (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (henergy : ∀ u v : ℝ, |u| < ρ → |v| < ρ →
      (1 - ρ) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) ≤
        profile.energy (isolatedTubeCoordinate a u v)) :
    Tendsto (fun ε : ℝ => ∫ p : ℝ × ℝ,
      weightedIsolatedScaledDensity profile test a ρ ε p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ, isolatedLimitKernel profile a p ∂volume) *
        test (a, 1))) := by
  have hDCT : Tendsto (fun ε : ℝ => ∫ p : ℝ × ℝ,
      weightedIsolatedScaledDensity profile test a ρ ε p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        isolatedLimitKernel profile a p * test (a, 1) ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ => Real.exp (ρ ^ 2 / 2 - a ^ 2 / 4) *
        Real.exp (-((1 - ρ) ^ 2 * (c ^ 2 * p.1 ^ 2 + p.2 ^ 2)) / 2))
    · filter_upwards with ε
      have hkernel : Continuous (isolatedScaledKernel profile a ε) := by
        unfold isolatedScaledKernel scaledRootResidual
        have hd : Continuous (dslope profile.g a) := by
          apply continuousOn_univ.mp
          exact (continuousOn_dslope (s := Set.univ) (by simp)).2
            ⟨profile.contDiff_three.continuous.continuousOn,
              profile.contDiff_three.differentiable (by norm_num) a⟩
        fun_prop
      have hmeas : MeasurableSet (isolatedScaledWindow ρ ε) :=
        measurableSet_isolatedScaledWindow ρ ε
      have hdensity : AEStronglyMeasurable (isolatedScaledDensity profile a ρ ε) volume :=
        hkernel.aestronglyMeasurable.indicator hmeas
      have htestcont : Continuous fun p : ℝ × ℝ => test (physicalRescaling a ε p) := by
        apply htest.comp
        unfold physicalRescaling
        fun_prop
      exact hdensity.mul htestcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Filter.Eventually.of_forall fun p => by
        rw [weightedIsolatedScaledDensity, norm_mul]
        have hdensity : ‖isolatedScaledDensity profile a ρ ε p‖ ≤
            Real.exp (ρ ^ 2 / 2 - a ^ 2 / 4) *
              Real.exp (-((1 - ρ) ^ 2 * (c ^ 2 * p.1 ^ 2 + p.2 ^ 2)) / 2) := by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · by_cases hp : p ∈ isolatedScaledWindow ρ ε
            · simpa [isolatedScaledDensity, Set.indicator_of_mem hp] using
                isolatedScaledKernel_le_majorant profile ha hε hρ henergy hp.1 hp.2
            · simp [isolatedScaledDensity, Set.indicator_of_notMem hp]
              positivity
          · unfold isolatedScaledDensity isolatedScaledKernel
            by_cases hp : p ∈ isolatedScaledWindow ρ ε
            · rw [Set.indicator_of_mem hp]
              positivity
            · simp [Set.indicator_of_notMem hp]
        exact (mul_le_mul hdensity (hbound _) (norm_nonneg _) (by positivity)).trans
          (by simp)
    · exact integrable_isolated_majorant hρhalf hc
    · exact Filter.Eventually.of_forall
          (weightedIsolatedScaledDensity_tendsto profile htest a hρ)
  simpa only [integral_mul_const] using hDCT

theorem physicalRootBox_weighted_eq_scaled
    (profile : PeriodicSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    {a ρ ε : ℝ} (ha : profile.g a = 0) (hε : 0 < ε) :
    (∫ z in physicalRootBox a ρ,
      profilePhysicalDensity profile ε z * test z ∂volume) =
      ε ^ 2 * standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, weightedIsolatedScaledDensity profile test a ρ ε p ∂volume := by
  have hcov := VPSP.P2ProfileIsolatedChangeOfVariables.integralOn_image_isolatedRescaling_eq
    a hε (isolatedScaledWindow ρ ε) (measurableSet_isolatedScaledWindow ρ ε)
    (fun z => profilePhysicalDensity profile ε z * test z)
  have hmap : (fun q : ℝ × ℝ =>
      VPSP.P2ProfileIsolatedRescaling.isolatedRescaling a ε q.1 q.2) =
      physicalRescaling a ε := by
    funext q
    rfl
  rw [hmap, physicalRescaling_image_window (ne_of_gt hε)] at hcov
  calc
    (∫ z in physicalRootBox a ρ,
      profilePhysicalDensity profile ε z * test z ∂volume) =
        ε ^ 2 * ∫ p in isolatedScaledWindow ρ ε,
          profilePhysicalDensity profile ε (physicalRescaling a ε p) *
            test (physicalRescaling a ε p) ∂volume := hcov
    _ = ε ^ 2 * ∫ p in isolatedScaledWindow ρ ε,
          (standardGaussianNormalizingConstant 2 *
            isolatedScaledKernel profile a ε p) *
              test (physicalRescaling a ε p) ∂volume := by
      congr 1
      apply setIntegral_congr_fun (measurableSet_isolatedScaledWindow ρ ε)
      intro p _
      dsimp
      rw [profilePhysicalDensity_rescaled profile ha (ne_of_gt hε)]
    _ = ε ^ 2 * standardGaussianNormalizingConstant 2 *
          ∫ p in isolatedScaledWindow ρ ε,
            isolatedScaledKernel profile a ε p *
              test (physicalRescaling a ε p) ∂volume := by
      simp_rw [mul_assoc]
      rw [integral_const_mul]
    _ = ε ^ 2 * standardGaussianNormalizingConstant 2 *
          ∫ p : ℝ × ℝ,
            weightedIsolatedScaledDensity profile test a ρ ε p ∂volume := by
      congr 1
      unfold weightedIsolatedScaledDensity isolatedScaledDensity
      rw [← integral_indicator (measurableSet_isolatedScaledWindow ρ ε)]
      congr 1
      funext p
      by_cases hp : p ∈ isolatedScaledWindow ρ ε
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]

def isolatedWeightedScaledCellMass (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (ρ ε : ℝ) (i : RootLabel profile) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ,
      weightedIsolatedScaledDensity profile test
        (profile.periodicRootPoint i.1.1 i.2) ρ ε p ∂volume

theorem isolatedWeightedScaledCellMass_tendsto
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1)
    {ρ δ c : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|)
    (i : RootLabel profile) :
    Tendsto (fun ε : ℝ => isolatedWeightedScaledCellMass profile test ρ ε i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (isolatedCellCoefficient profile i *
        test (profile.periodicRootPoint i.1.1 i.2, 1))) := by
  have ha := profile.periodicRootPoint_is_root i.1.2 i.2
  have hlocal := weightedIsolatedScaledDensity_integral_tendsto profile htest hbound
    ha hρ hρhalf hc
    (common_radius_energy_lower profile hρδ hρhalf hc hcoercive i)
  have h := hlocal.const_mul (standardGaussianNormalizingConstant 2)
  have hlimit : standardGaussianNormalizingConstant 2 *
      ((∫ p : ℝ × ℝ,
        isolatedLimitKernel profile (profile.periodicRootPoint i.1.1 i.2) p ∂volume) *
          test (profile.periodicRootPoint i.1.1 i.2, 1)) =
      isolatedCellCoefficient profile i *
        test (profile.periodicRootPoint i.1.1 i.2, 1) := by
    rw [← mul_assoc, normalized_integral_isolatedLimitKernel profile ha]
    simp [isolatedCellCoefficient, deriv_periodicRootPoint]
  simpa only [isolatedWeightedScaledCellMass, hlimit] using h

theorem norm_physical_weighted_setIntegral_le_mass
    (profile : PeriodicSimpleRootProfile) (ε : ℝ)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1) :
    ‖∫ z in S, profilePhysicalDensity profile ε z * test z ∂volume‖ ≤
      ∫ z in S, profilePhysicalDensity profile ε z ∂volume := by
  have hC := (standardGaussianNormalizingConstant_pos 2).le
  simp_rw [normalized_density_eq_classDensity profile ε]
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left
    (norm_weighted_setIntegral_le_mass profile ε S hS htest hbound) hC

theorem isolatedWeightedScaledCellMass_norm_le_majorant
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1)
    {ρ δ c ε : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|)
    (i : RootLabel profile) :
    ‖isolatedWeightedScaledCellMass profile test ρ ε i‖ ≤
      isolatedCellMajorant profile ρ c i := by
  let a := profile.periodicRootPoint i.1.1 i.2
  have ha : profile.g a = 0 := profile.periodicRootPoint_is_root i.1.2 i.2
  have hweighted := physicalRootBox_weighted_eq_scaled profile test ha hε
    (ρ := ρ)
  have hmass := physicalRootBox_mass_eq_scaled profile ha hε (δ := ρ)
  have hboundcell := norm_physical_weighted_setIntegral_le_mass
    profile ε (physicalRootBox a ρ)
    (measurableSet_rootBoxFamily profile ρ i)
    htest hbound
  have hscaled : ε ^ 2 * ‖isolatedWeightedScaledCellMass profile test ρ ε i‖ ≤
      ε ^ 2 * isolatedScaledCellMass profile ρ ε i := by
    have hw : (∫ z in physicalRootBox a ρ,
        profilePhysicalDensity profile ε z * test z ∂volume) =
        ε ^ 2 * isolatedWeightedScaledCellMass profile test ρ ε i := by
      simpa [isolatedWeightedScaledCellMass, a, mul_assoc] using hweighted
    have hm : (∫ z in physicalRootBox a ρ,
        profilePhysicalDensity profile ε z ∂volume) =
        ε ^ 2 * isolatedScaledCellMass profile ρ ε i := by
      simpa [isolatedScaledCellMass, a, mul_assoc] using hmass
    rw [hw, hm, norm_mul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hε)]
      at hboundcell
    exact hboundcell
  have hle : ‖isolatedWeightedScaledCellMass profile test ρ ε i‖ ≤
      isolatedScaledCellMass profile ρ ε i := by
    exact le_of_mul_le_mul_left hscaled (sq_pos_of_pos hε)
  exact hle.trans
    (isolatedScaledCellMass_le_majorant profile hε hρ hρδ hρhalf hc hcoercive i)

theorem isolatedWeightedScaledCellMass_tsum_tendsto
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1)
    {ρ δ c : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|) :
    Tendsto (fun ε : ℝ => ∑' i : RootLabel profile,
      isolatedWeightedScaledCellMass profile test ρ ε i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i : RootLabel profile,
        isolatedCellCoefficient profile i *
          test (profile.periodicRootPoint i.1.1 i.2, 1))) := by
  apply tendsto_tsum_of_dominated_convergence
    (summable_isolatedCellMajorant profile ρ c)
    (isolatedWeightedScaledCellMass_tendsto profile htest hbound
      hρ hρδ hρhalf hc hcoercive)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  intro i
  exact isolatedWeightedScaledCellMass_norm_le_majorant profile htest hbound
    hε hρ hρδ hρhalf hc hcoercive i

theorem physicalRootUnion_weighted_eq_scaledSeries
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1)
    {ρ σ δ c ε : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hρδ : ρ < δ) (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hρsep : 2 * ρ ≤ σ)
    (hsep : ∀ a b : ℝ, a ∈ profile.repeatedRoots → b ∈ profile.repeatedRoots →
      a ≠ b → σ ≤ |a - b|)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|) :
    (∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
      profilePhysicalDensity profile ε z * test z ∂volume) =
        ε ^ 2 * ∑' i : RootLabel profile,
          isolatedWeightedScaledCellMass profile test ρ ε i := by
  have hint : Integrable
      (fun z => profilePhysicalDensity profile ε z * test z) volume := by
    have h := (integrable_profileClassDensity_mul_test profile ε htest hbound).const_mul
      (standardGaussianNormalizingConstant 2)
    convert h using 1
    funext z
    rw [normalized_density_eq_classDensity profile ε z]
    ring
  have hhas := hasSum_integral_rootBoxFamily profile hρsep hsep hint
  have hseries : Summable (isolatedWeightedScaledCellMass profile test ρ ε) :=
    (summable_isolatedCellMajorant profile ρ c).of_norm_bounded
      (isolatedWeightedScaledCellMass_norm_le_majorant profile htest hbound
        hε hρ hρδ hρhalf hc hcoercive)
  have hcell (i : RootLabel profile) :
      (∫ z in rootBoxFamily profile ρ i,
        profilePhysicalDensity profile ε z * test z ∂volume) =
        ε ^ 2 * isolatedWeightedScaledCellMass profile test ρ ε i := by
    simpa [rootBoxFamily, isolatedWeightedScaledCellMass, mul_assoc] using
      physicalRootBox_weighted_eq_scaled profile test
        (profile.periodicRootPoint_is_root i.1.2 i.2) hε (ρ := ρ)
  calc
    (∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
      profilePhysicalDensity profile ε z * test z ∂volume) =
        ∑' i : RootLabel profile,
          ∫ z in rootBoxFamily profile ρ i,
            profilePhysicalDensity profile ε z * test z ∂volume := hhas.tsum_eq.symm
    _ = ∑' i : RootLabel profile,
          ε ^ 2 * isolatedWeightedScaledCellMass profile test ρ ε i := by
      apply tsum_congr
      exact hcell
    _ = ε ^ 2 * ∑' i : RootLabel profile,
          isolatedWeightedScaledCellMass profile test ρ ε i := hseries.tsum_mul_left _

def rootUnionPhysicalMass (profile : PeriodicSimpleRootProfile)
    (ρ ε : ℝ) : ℝ :=
  ∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
    profilePhysicalDensity profile ε z ∂volume

def rootUnionPhysicalWeightedMass (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (ρ ε : ℝ) : ℝ :=
  ∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
    profilePhysicalDensity profile ε z * test z ∂volume

/-- Conditioning the actual Gaussian-prior posterior on the literal
physical root-box union cancels the whole-plane evidence. -/
def rootUnionConditionalExpectation (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (ρ ε : ℝ) : ℝ :=
  rootUnionPhysicalWeightedMass profile test ρ ε /
    rootUnionPhysicalMass profile ρ ε

/-- Exact Bayes cancellation: the normalized prior constant disappears when
the whole-plane posterior is conditioned on the physical root union. -/
theorem rootUnionConditionalExpectation_bayes
    (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (ρ ε : ℝ) :
    rootUnionConditionalExpectation profile test ρ ε =
      (∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
        N2ProfileClassPhysicalCemetery20260927.profileClassDensity profile ε z *
          test z ∂volume) /
      (∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
        N2ProfileClassPhysicalCemetery20260927.profileClassDensity profile ε z ∂volume) := by
  unfold rootUnionConditionalExpectation rootUnionPhysicalWeightedMass
    rootUnionPhysicalMass
  simp_rw [normalized_density_eq_classDensity profile ε]
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  have hC : standardGaussianNormalizingConstant 2 ≠ 0 :=
    ne_of_gt (standardGaussianNormalizingConstant_pos 2)
  by_cases hD : (∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
      N2ProfileClassPhysicalCemetery20260927.profileClassDensity profile ε z ∂volume) = 0
  · simp [hD]
  · field_simp [hC, hD]

theorem rootUnionConditionalExpectation_limit_of_commonRadius
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1)
    {ρ σ δ c : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hρsep : 2 * ρ ≤ σ)
    (hsep : ∀ a b : ℝ, a ∈ profile.repeatedRoots → b ∈ profile.repeatedRoots →
      a ≠ b → σ ≤ |a - b|)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|) :
    Tendsto (fun ε : ℝ => rootUnionConditionalExpectation profile test ρ ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑' i : RootLabel profile,
        isolatedCellCoefficient profile i *
          test (profile.periodicRootPoint i.1.1 i.2, 1)) /
        (∑' i : RootLabel profile, isolatedCellCoefficient profile i))) := by
  have hnumSeries := isolatedWeightedScaledCellMass_tsum_tendsto profile
    htest hbound hρ hρδ hρhalf hc hcoercive
  have hdenSeries := isolatedScaledCellMass_tsum_tendsto profile
    hρ hρδ hρhalf hc hcoercive
  have hnum : Tendsto (fun ε : ℝ =>
      rootUnionPhysicalWeightedMass profile test ρ ε / ε ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i : RootLabel profile,
        isolatedCellCoefficient profile i *
          test (profile.periodicRootPoint i.1.1 i.2, 1))) := by
    have heq : (fun ε : ℝ =>
        rootUnionPhysicalWeightedMass profile test ρ ε / ε ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => ∑' i : RootLabel profile,
          isolatedWeightedScaledCellMass profile test ρ ε i) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      rw [rootUnionPhysicalWeightedMass,
        physicalRootUnion_weighted_eq_scaledSeries profile htest hbound
          hε hρ hρδ hρhalf hc hρsep hsep hcoercive]
      field_simp [ne_of_gt hε]
    exact hnumSeries.congr' heq.symm
  have hden : Tendsto (fun ε : ℝ =>
      rootUnionPhysicalMass profile ρ ε / ε ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i : RootLabel profile, isolatedCellCoefficient profile i)) := by
    have heq : (fun ε : ℝ =>
        rootUnionPhysicalMass profile ρ ε / ε ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => ∑' i : RootLabel profile,
          isolatedScaledCellMass profile ρ ε i) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      rw [rootUnionPhysicalMass,
        physicalRootUnion_mass_eq_scaledSeries profile hε hρ hρδ hρhalf hc
          hρsep hsep hcoercive]
      field_simp [ne_of_gt hε]
    exact hdenSeries.congr' heq.symm
  have hA : 0 < ∑' i : RootLabel profile, isolatedCellCoefficient profile i :=
    isolatedTotalCoefficient_pos profile
  have hdenpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < rootUnionPhysicalMass profile ρ ε / ε ^ 2 :=
    hden.eventually (isOpen_Ioi.mem_nhds hA)
  have hratio := hnum.div hden (ne_of_gt hA)
  have heq : (fun ε : ℝ => rootUnionConditionalExpectation profile test ρ ε) =ᶠ[
      𝓝[>] (0 : ℝ)]
      (fun ε =>
        (rootUnionPhysicalWeightedMass profile test ρ ε / ε ^ 2) /
          (rootUnionPhysicalMass profile ρ ε / ε ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin, hdenpos] with ε hε hD
    change 0 < ε at hε
    have hE : rootUnionPhysicalMass profile ρ ε ≠ 0 := by
      intro hz
      simp [hz] at hD
    unfold rootUnionConditionalExpectation
    field_simp [ne_of_gt hε, hE]
  exact hratio.congr' heq.symm

/-- Every periodic simple-root profile supplies a common physical radius
for a genuine countable atomic conditional posterior law. -/
theorem exists_rootUnionConditionalExpectation_unitBL_atomic_limit
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      ∀ test : ℝ × ℝ → ℝ, IsUnitBoundedLipschitz test →
        Tendsto (fun ε : ℝ => rootUnionConditionalExpectation profile test ρ ε)
          (𝓝[>] (0 : ℝ))
          (𝓝 ((∑' i : RootLabel profile,
            isolatedCellCoefficient profile i *
              test (profile.periodicRootPoint i.1.1 i.2, 1)) /
            (∑' i : RootLabel profile, isolatedCellCoefficient profile i))) := by
  obtain ⟨ρ, σ, δ, c, hρ, _hσ, _hδ, hc, _hρthird, hρδ,
    hρquarter, hρsep, hsep, hcoercive⟩ := exists_common_root_box_radius profile
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  refine ⟨ρ, hρ, hρquarter, ?_⟩
  intro test htest
  exact rootUnionConditionalExpectation_limit_of_commonRadius profile
    htest.2.continuous htest.1 hρ hρδ hρhalf hc hρsep hsep hcoercive

def rootAtomicWeight (profile : PeriodicSimpleRootProfile)
    (i : RootLabel profile) : ℝ :=
  isolatedCellCoefficient profile i /
    (∑' j : RootLabel profile, isolatedCellCoefficient profile j)

theorem rootAtomicWeight_pos (profile : PeriodicSimpleRootProfile)
    (i : RootLabel profile) : 0 < rootAtomicWeight profile i := by
  exact div_pos (isolatedCellCoefficient_pos profile i)
    (isolatedTotalCoefficient_pos profile)

theorem rootAtomicWeight_tsum_eq_one (profile : PeriodicSimpleRootProfile) :
    (∑' i : RootLabel profile, rootAtomicWeight profile i) = 1 := by
  let A := ∑' i : RootLabel profile, isolatedCellCoefficient profile i
  have hA : A ≠ 0 := ne_of_gt (isolatedTotalCoefficient_pos profile)
  have hsum := (summable_isolatedCellCoefficient profile).tsum_mul_right A⁻¹
  change (∑' i : RootLabel profile,
    isolatedCellCoefficient profile i * A⁻¹) =
      (∑' i : RootLabel profile, isolatedCellCoefficient profile i) * A⁻¹ at hsum
  simpa [rootAtomicWeight, div_eq_mul_inv, A, hA] using hsum

#print axioms VPSP.N3ProfileRootUnionConditionalAtomicLaw20260927.exists_rootUnionConditionalExpectation_unitBL_atomic_limit
#print axioms VPSP.N3ProfileRootUnionConditionalAtomicLaw20260927.rootAtomicWeight_tsum_eq_one

end
end VPSP.N3ProfileRootUnionConditionalAtomicLaw20260927
