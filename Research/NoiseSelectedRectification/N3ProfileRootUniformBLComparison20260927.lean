import Research.NoiseSelectedRectification.N3ProfileRootUniformBLFirstCorrection20260927
import Research.NoiseSelectedRectification.N3ProfilePhysicalUniformBLRate20260927

namespace VPSP.N3ProfileRootUniformBLComparison20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileClassIsolatedPhysicalCOV20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N3ProfileRootUnionConditionalAtomicLaw20260927
open VPSP.N3ProfileRootUniformBLFirstCorrection20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

private theorem test_root_difference_le_displacement
    (profile : PeriodicSimpleRootProfile) (i : RootLabel profile)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test)
    (z : ℝ × ℝ) :
    |test z - test (profile.periodicRootPoint i.1.1 i.2, 1)| ≤
      2 * rootDisplacementTest profile i z := by
  let a : ℝ × ℝ := (profile.periodicRootPoint i.1.1 i.2, 1)
  have hdist : |test z - test a| ≤ dist z a := by
    simpa [Real.dist_eq] using htest.2.dist_le_mul z a
  have htwo : |test z - test a| ≤ 2 := by
    calc
      |test z - test a| ≤ |test z| + |test a| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (by simpa only [Real.norm_eq_abs] using htest.1 z)
        (by simpa only [Real.norm_eq_abs] using htest.1 a)
      _ = 2 := by norm_num
  change |test z - test a| ≤ 2 * min 1 (dist z a)
  rcases le_total (dist z a) 1 with h | h
  · rw [min_eq_right h]
    nlinarith [dist_nonneg (x := z) (y := a)]
  · rw [min_eq_left h]
    nlinarith [dist_nonneg (x := z) (y := a)]

private theorem physical_root_cell_deviation_bound
    (profile : PeriodicSimpleRootProfile) (i : RootLabel profile)
    (ρ ε : ℝ) {test : ℝ × ℝ → ℝ}
    (htest : IsUnitBoundedLipschitz test) :
    |(∫ z in rootBoxFamily profile ρ i,
        profilePhysicalDensity profile ε z * test z ∂volume) -
      test (profile.periodicRootPoint i.1.1 i.2, 1) *
        (∫ z in rootBoxFamily profile ρ i,
          profilePhysicalDensity profile ε z ∂volume)| ≤
      2 * ∫ z in rootBoxFamily profile ρ i,
        profilePhysicalDensity profile ε z * rootDisplacementTest profile i z ∂volume := by
  let a : ℝ × ℝ := (profile.periodicRootPoint i.1.1 i.2, 1)
  let d := profilePhysicalDensity profile ε
  let D := rootDisplacementTest profile i
  have hdc : Continuous d := by
    unfold d profilePhysicalDensity PeriodicSimpleRootProfile.energy
      PeriodicSimpleRootProfile.forward
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  have hbase : Integrable d volume := integrable_profilePhysicalDensity profile ε
  have hD : Integrable (fun z => d z * D z) volume := by
    apply hbase.mul_bdd
    · exact (rootDisplacementTest_continuous profile i).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (rootDisplacementTest_bound profile i)
  have htestInt : Integrable (fun z => d z * test z) volume := by
    apply hbase.mul_bdd
    · exact htest.2.continuous.aestronglyMeasurable
    · exact Filter.Eventually.of_forall htest.1
  have hconst : Integrable (fun z => d z * test a) volume := hbase.mul_const _
  have hdiff : Integrable (fun z => d z * (test z - test a)) volume := by
    convert htestInt.sub hconst using 1
    funext z
    simp [Pi.sub_apply, mul_sub, mul_comm]
  have hS : MeasurableSet (rootBoxFamily profile ρ i) :=
    measurableSet_rootBoxFamily profile ρ i
  have hbound :
      ‖∫ z in rootBoxFamily profile ρ i,
          d z * (test z - test a) ∂volume‖ ≤
        2 * ∫ z in rootBoxFamily profile ρ i, d z * D z ∂volume := by
    calc
      _ ≤ ∫ z in rootBoxFamily profile ρ i,
          ‖d z * (test z - test a)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ z in rootBoxFamily profile ρ i,
          2 * (d z * D z) ∂volume := by
        apply setIntegral_mono_on hdiff.norm.integrableOn (hD.const_mul 2).integrableOn hS
        intro z _
        have hd : 0 ≤ d z := by
          dsimp [d]
          rw [normalized_density_eq_classDensity]
          exact mul_nonneg (standardGaussianNormalizingConstant_pos 2).le
            (profileClassDensity_nonneg profile ε z)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hd, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (test_root_difference_le_displacement profile i htest z) hd |>.trans_eq (by ring)
      _ = 2 * ∫ z in rootBoxFamily profile ρ i, d z * D z ∂volume := by
        rw [integral_const_mul]
  have heq : (∫ z in rootBoxFamily profile ρ i,
      d z * (test z - test a) ∂volume) =
      (∫ z in rootBoxFamily profile ρ i, d z * test z ∂volume) -
        test a * ∫ z in rootBoxFamily profile ρ i, d z ∂volume := by
    simp_rw [mul_sub]
    rw [integral_sub htestInt.integrableOn hconst.integrableOn]
    rw [integral_mul_const]
    ring
  simpa only [Real.norm_eq_abs, heq] using hbound

private theorem scaled_root_cell_deviation_bound
    (profile : PeriodicSimpleRootProfile) (i : RootLabel profile)
    {ρ ε : ℝ} (hε : 0 < ε) {test : ℝ × ℝ → ℝ}
    (htest : IsUnitBoundedLipschitz test) :
    |isolatedWeightedScaledCellMass profile test ρ ε i -
      isolatedScaledCellMass profile ρ ε i *
        test (profile.periodicRootPoint i.1.1 i.2, 1)| ≤
      2 * isolatedWeightedScaledCellMass profile
        (rootDisplacementTest profile i) ρ ε i := by
  let a := profile.periodicRootPoint i.1.1 i.2
  have ha : profile.g a = 0 := profile.periodicRootPoint_is_root i.1.2 i.2
  have hw : (∫ z in rootBoxFamily profile ρ i,
      profilePhysicalDensity profile ε z * test z ∂volume) =
      ε ^ 2 * isolatedWeightedScaledCellMass profile test ρ ε i := by
    simpa [rootBoxFamily, isolatedWeightedScaledCellMass, a, mul_assoc] using
      physicalRootBox_weighted_eq_scaled profile test ha hε (ρ := ρ)
  have hm : (∫ z in rootBoxFamily profile ρ i,
      profilePhysicalDensity profile ε z ∂volume) =
      ε ^ 2 * isolatedScaledCellMass profile ρ ε i := by
    simpa [rootBoxFamily, isolatedScaledCellMass, a, mul_assoc] using
      physicalRootBox_mass_eq_scaled profile ha hε (δ := ρ)
  have hd : (∫ z in rootBoxFamily profile ρ i,
      profilePhysicalDensity profile ε z * rootDisplacementTest profile i z ∂volume) =
      ε ^ 2 * isolatedWeightedScaledCellMass profile
        (rootDisplacementTest profile i) ρ ε i := by
    simpa [rootBoxFamily, isolatedWeightedScaledCellMass, a, mul_assoc] using
      physicalRootBox_weighted_eq_scaled profile
        (rootDisplacementTest profile i) ha hε (ρ := ρ)
  have h := physical_root_cell_deviation_bound profile i ρ ε htest
  rw [hw, hm, hd] at h
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hscaled : ε ^ 2 *
      |isolatedWeightedScaledCellMass profile test ρ ε i -
        isolatedScaledCellMass profile ρ ε i * test (a, 1)| ≤
      ε ^ 2 * (2 * isolatedWeightedScaledCellMass profile
        (rootDisplacementTest profile i) ρ ε i) := by
    have heq : ε ^ 2 * isolatedWeightedScaledCellMass profile test ρ ε i -
        test (a, 1) * (ε ^ 2 * isolatedScaledCellMass profile ρ ε i) =
        ε ^ 2 * (isolatedWeightedScaledCellMass profile test ρ ε i -
          isolatedScaledCellMass profile ρ ε i * test (a, 1)) := by ring
    rw [heq, abs_mul, abs_of_pos hsq] at h
    convert h using 1; ring
  exact le_of_mul_le_mul_left hscaled hsq

private theorem scaled_root_cell_atomic_bound
    (profile : PeriodicSimpleRootProfile) (i : RootLabel profile)
    {ρ ε : ℝ} (hε : 0 < ε) {test : ℝ × ℝ → ℝ}
    (htest : IsUnitBoundedLipschitz test) :
    |isolatedWeightedScaledCellMass profile test ρ ε i -
      isolatedCellCoefficient profile i *
        test (profile.periodicRootPoint i.1.1 i.2, 1)| ≤
      |isolatedScaledCellMass profile ρ ε i - isolatedCellCoefficient profile i| +
        2 * isolatedWeightedScaledCellMass profile
          (rootDisplacementTest profile i) ρ ε i := by
  let t := test (profile.periodicRootPoint i.1.1 i.2, 1)
  have ht : |t| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using htest.1 _
  have hcell := scaled_root_cell_deviation_bound profile i (ρ := ρ) hε htest
  change |isolatedWeightedScaledCellMass profile test ρ ε i -
      isolatedCellCoefficient profile i * t| ≤
    |isolatedScaledCellMass profile ρ ε i - isolatedCellCoefficient profile i| +
      2 * isolatedWeightedScaledCellMass profile
        (rootDisplacementTest profile i) ρ ε i
  calc
    _ ≤ |isolatedWeightedScaledCellMass profile test ρ ε i -
          isolatedScaledCellMass profile ρ ε i * t| +
        |isolatedScaledCellMass profile ρ ε i * t -
          isolatedCellCoefficient profile i * t| := by
        have heq : isolatedWeightedScaledCellMass profile test ρ ε i -
            isolatedCellCoefficient profile i * t =
          (isolatedWeightedScaledCellMass profile test ρ ε i -
            isolatedScaledCellMass profile ρ ε i * t) +
          (isolatedScaledCellMass profile ρ ε i * t -
            isolatedCellCoefficient profile i * t) := by ring
        rw [heq]
        exact abs_add_le _ _
    _ ≤ _ := by
      have hmul : |isolatedScaledCellMass profile ρ ε i * t -
          isolatedCellCoefficient profile i * t| ≤
          |isolatedScaledCellMass profile ρ ε i - isolatedCellCoefficient profile i| := by
        rw [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) ht
      linarith

/-- A finite-noise estimate, uniform over every unit bounded-Lipschitz
physical test, for the countable root-cell series. -/
theorem root_series_uniformBL_comparison
    (profile : PeriodicSimpleRootProfile)
    {ρ δ c ε : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤
        |profile.g (profile.periodicRootPoint r n + u)|)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test) :
    |(∑' i : RootLabel profile,
        isolatedWeightedScaledCellMass profile test ρ ε i) -
        rootWeightedCoefficient profile test| ≤
      (∑' i : RootLabel profile,
        |isolatedScaledCellMass profile ρ ε i -
          isolatedCellCoefficient profile i|) +
      2 * ∑' i : RootLabel profile,
        isolatedWeightedScaledCellMass profile
          (rootDisplacementTest profile i) ρ ε i := by
  have hMaj := summable_isolatedCellMajorant profile ρ c
  have hC := summable_isolatedCellCoefficient profile
  have hM : Summable (isolatedScaledCellMass profile ρ ε) :=
    hMaj.of_nonneg_of_le
      (isolatedScaledCellMass_nonneg profile ρ ε)
      (isolatedScaledCellMass_le_majorant profile hε hρ hρδ hρhalf hc hcoercive)
  have hErr : Summable (fun i : RootLabel profile =>
      |isolatedScaledCellMass profile ρ ε i -
        isolatedCellCoefficient profile i|) := (hM.sub hC).abs
  have hW : Summable (isolatedWeightedScaledCellMass profile test ρ ε) :=
    hMaj.of_norm_bounded
      (isolatedWeightedScaledCellMass_norm_le_majorant profile
        htest.2.continuous htest.1 hε hρ hρδ hρhalf hc hcoercive)
  have hD : Summable (fun i : RootLabel profile =>
      isolatedWeightedScaledCellMass profile
        (rootDisplacementTest profile i) ρ ε i) := by
    apply hMaj.of_norm_bounded
    intro i
    exact isolatedWeightedScaledCellMass_norm_le_majorant profile
      (rootDisplacementTest_continuous profile i)
      (rootDisplacementTest_bound profile i)
      hε hρ hρδ hρhalf hc hcoercive i
  have hCt : Summable (fun i : RootLabel profile =>
      isolatedCellCoefficient profile i *
        test (profile.periodicRootPoint i.1.1 i.2, 1)) := by
    apply hC.of_norm_bounded
    intro i
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (isolatedCellCoefficient_pos profile i).le]
    exact mul_le_of_le_one_right
      (isolatedCellCoefficient_pos profile i).le (htest.1 _)
  have hDiff : Summable (fun i : RootLabel profile =>
      isolatedWeightedScaledCellMass profile test ρ ε i -
        isolatedCellCoefficient profile i *
          test (profile.periodicRootPoint i.1.1 i.2, 1)) := hW.sub hCt
  have hRHS : Summable (fun i : RootLabel profile =>
      |isolatedScaledCellMass profile ρ ε i -
        isolatedCellCoefficient profile i| +
        2 * isolatedWeightedScaledCellMass profile
          (rootDisplacementTest profile i) ρ ε i) :=
    hErr.add (hD.mul_left 2)
  have hsum := Summable.tsum_le_tsum
    (fun i : RootLabel profile =>
      scaled_root_cell_atomic_bound profile i (ρ := ρ) hε htest)
    hDiff.abs hRHS
  have htriangle :
      |∑' i : RootLabel profile,
        (isolatedWeightedScaledCellMass profile test ρ ε i -
          isolatedCellCoefficient profile i *
            test (profile.periodicRootPoint i.1.1 i.2, 1))| ≤
      ∑' i : RootLabel profile,
        |isolatedWeightedScaledCellMass profile test ρ ε i -
          isolatedCellCoefficient profile i *
            test (profile.periodicRootPoint i.1.1 i.2, 1)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hDiff.norm
  unfold rootWeightedCoefficient
  rw [← hW.tsum_sub hCt]
  calc
    _ ≤ ∑' i : RootLabel profile,
        |isolatedWeightedScaledCellMass profile test ρ ε i -
          isolatedCellCoefficient profile i *
            test (profile.periodicRootPoint i.1.1 i.2, 1)| := htriangle
    _ ≤ ∑' i : RootLabel profile,
        (|isolatedScaledCellMass profile ρ ε i -
            isolatedCellCoefficient profile i| +
          2 * isolatedWeightedScaledCellMass profile
            (rootDisplacementTest profile i) ρ ε i) := hsum
    _ = _ := by rw [hErr.tsum_add (hD.mul_left 2), hD.tsum_mul_left]

/-- The finite comparison and the two test-independent limits give one radius
and one eventual threshold for every unit bounded-Lipschitz test. -/
theorem exists_root_series_uniformBL_limit
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      ∀ η : ℝ, 0 < η →
        ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          ∀ test : ℝ × ℝ → ℝ, IsUnitBoundedLipschitz test →
            |(∑' i : RootLabel profile,
                isolatedWeightedScaledCellMass profile test ρ ε i) -
              rootWeightedCoefficient profile test| < η := by
  obtain ⟨ρ, σ, δ, c, hρ, _hσ, _hδ, hc, _hρthird, hρδ,
    hρquarter, hρsep, hsep, hcoercive⟩ :=
      exists_common_root_box_radius profile
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  have hmass := isolatedScaledCellMass_l1_tendsto profile
    hρ hρδ hρhalf hc hcoercive
  have hdisp := rootDisplacementScaledSeries_tendsto_zero profile
    hρ hρδ hρhalf hc hcoercive
  have herror : Tendsto (fun ε : ℝ =>
      (∑' i : RootLabel profile,
        |isolatedScaledCellMass profile ρ ε i -
          isolatedCellCoefficient profile i|) +
      2 * ∑' i : RootLabel profile,
        isolatedWeightedScaledCellMass profile
          (rootDisplacementTest profile i) ρ ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hmass.add (hdisp.const_mul 2)
  refine ⟨ρ, hρ, hρquarter, ?_⟩
  intro η hη
  filter_upwards [herror.eventually (Iio_mem_nhds hη), self_mem_nhdsWithin]
    with ε herr hε test htest
  exact (root_series_uniformBL_comparison profile hε hρ hρδ hρhalf hc
    hcoercive htest).trans_lt herr

/-- The same threshold controls the actual physical weighted numerator on
all root boxes, divided by ε². -/
theorem exists_root_union_uniformBL_secondOrder_limit
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      ∀ η : ℝ, 0 < η →
        ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          ∀ test : ℝ × ℝ → ℝ, IsUnitBoundedLipschitz test →
            |rootUnionPhysicalWeightedMass profile test ρ ε / ε ^ 2 -
              rootWeightedCoefficient profile test| < η := by
  obtain ⟨ρ, σ, δ, c, hρ, _hσ, _hδ, hc, _hρthird, hρδ,
    hρquarter, hρsep, hsep, hcoercive⟩ :=
      exists_common_root_box_radius profile
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  have hmass := isolatedScaledCellMass_l1_tendsto profile
    hρ hρδ hρhalf hc hcoercive
  have hdisp := rootDisplacementScaledSeries_tendsto_zero profile
    hρ hρδ hρhalf hc hcoercive
  have herror : Tendsto (fun ε : ℝ =>
      (∑' i : RootLabel profile,
        |isolatedScaledCellMass profile ρ ε i -
          isolatedCellCoefficient profile i|) +
      2 * ∑' i : RootLabel profile,
        isolatedWeightedScaledCellMass profile
          (rootDisplacementTest profile i) ρ ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hmass.add (hdisp.const_mul 2)
  refine ⟨ρ, hρ, hρquarter, ?_⟩
  intro η hη
  filter_upwards [herror.eventually (Iio_mem_nhds hη), self_mem_nhdsWithin]
    with ε herr hε test htest
  change 0 < ε at hε
  have heq : rootUnionPhysicalWeightedMass profile test ρ ε / ε ^ 2 =
      ∑' i : RootLabel profile,
        isolatedWeightedScaledCellMass profile test ρ ε i := by
    unfold rootUnionPhysicalWeightedMass
    rw [physicalRootUnion_weighted_eq_scaledSeries profile htest.2.continuous
      htest.1 hε hρ hρδ hρhalf hc hρsep hsep hcoercive]
    field_simp [ne_of_gt hε]
  rw [heq]
  exact (root_series_uniformBL_comparison profile hε hρ hρδ hρhalf hc
    hcoercive htest).trans_lt herr

/-- Uniform convergence for the literal class-density numerator on the full
physical root-box union. -/
theorem exists_literal_root_union_uniformBL_secondOrder_limit
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      ∀ η : ℝ, 0 < η →
        ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          ∀ test : ℝ × ℝ → ℝ, IsUnitBoundedLipschitz test →
            |(standardGaussianNormalizingConstant 2 *
                ∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
                  profileClassRootBox profile ρ r n,
                  profileClassDensity profile ε z * test z ∂volume) / ε ^ 2 -
              rootWeightedCoefficient profile test| < η := by
  obtain ⟨ρ, hρ, hρquarter, hlim⟩ :=
    exists_root_union_uniformBL_secondOrder_limit profile
  refine ⟨ρ, hρ, hρquarter, ?_⟩
  intro η hη
  filter_upwards [hlim η hη] with ε hε test htest
  have heq : rootUnionPhysicalWeightedMass profile test ρ ε =
      standardGaussianNormalizingConstant 2 *
        ∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
          profileClassRootBox profile ρ r n,
          profileClassDensity profile ε z * test z ∂volume := by
    unfold rootUnionPhysicalWeightedMass
    rw [← rootBoxFamily_union_eq_classRootUnion profile ρ]
    have hdensity : ∀ z : ℝ × ℝ,
        profilePhysicalDensity profile ε z * test z =
          standardGaussianNormalizingConstant 2 *
            (profileClassDensity profile ε z * test z) := by
      intro z
      rw [normalized_density_eq_classDensity profile ε z]
      ring
    simp_rw [hdensity]
    rw [integral_const_mul]
  rw [← heq]
  exact hε test htest

#print axioms root_series_uniformBL_comparison
#print axioms exists_root_series_uniformBL_limit
#print axioms exists_root_union_uniformBL_secondOrder_limit
#print axioms exists_literal_root_union_uniformBL_secondOrder_limit

end
end VPSP.N3ProfileRootUniformBLComparison20260927
