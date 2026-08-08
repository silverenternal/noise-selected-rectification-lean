import Research.NoiseSelectedRectification.P1FullRadialTubeLaw
import Research.NoiseSelectedRectification.P1PlanarObservableSourceBridge
import Research.NoiseSelectedRectification.RadialTwistMidpointCausticVelocityAssembly

/-!
# Planar bounded-test assembly for the radial posterior witness

This module turns the exact one-circle source bridge into the first genuinely
ambient-plane numerator objects.  It deliberately separates the finite-noise
test contributions, their circle limits, and the eventual summable domination
needed before any countable Tannery assembly.
-/

namespace VPSP.P1PlanarPosteriorLaw

open Filter Topology MeasureTheory Set
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistMidpointCircleSeriesTannery
open VPSP.RadialTwistMidpointCausticTubePolarBridge
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistMidpointCausticTailSchedule
open VPSP.RadialTwistMidpointAdaptiveTubeSeries
open VPSP.RadialTwistMidpointCausticVelocityAssembly
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.P1FullRadialTubeLaw
open VPSP.P1RadialCircleBranchLaw
open VPSP.P1PlanarObservableTubeLaw
open VPSP.P1PlanarObservableSourceBridge

noncomputable section

/-- Exact source-space planar-test numerator of each complete physical circle
branch.  This uses the same branch indexing as the already-proved scalar tube
law, so no phase is duplicated. -/
def fullCircleTestContribution
    (test : (ℝ × ℝ) → ℝ) (epsilon : ℝ) : PhysicalCircleBranch → ℝ
  | .inl z => physicalIntegerCircleSourceTubeTestContribution test
      Real.pi Real.pi_pos z.1 epsilon
  | .inr n => physicalIntegerCircleSourceTubeTestContribution test
      Real.pi Real.pi_pos (n : ℤ) epsilon

/-- Limiting circle integral corresponding to `fullCircleTestContribution`.
For the constant test `1` this reduces to the established scalar full-circle
coefficient. -/
def fullCircleTestCoefficient
    (test : (ℝ × ℝ) → ℝ) : PhysicalCircleBranch → ℝ
  | .inl z =>
      planarObservableCircleIntegral test
        (Real.sqrt (integerCausticRadiusSq Real.pi z.1)) *
        oneCircleFullNormalCoefficient Real.pi
          (Real.sqrt (integerCausticRadiusSq Real.pi z.1))
  | .inr n =>
      planarObservableCircleIntegral test
        (Real.sqrt (positiveCausticRadiusSq Real.pi n)) *
        oneCircleFullNormalCoefficient Real.pi
          (Real.sqrt (positiveCausticRadiusSq Real.pi n))

private theorem physical_radius_sq_mem
    (n : ℤ) (hR : 0 < integerCausticRadiusSq Real.pi n) :
    Real.sqrt (integerCausticRadiusSq Real.pi n) ^ 2 ∈
      midpointCausticRadiusSqSet Real.pi := by
  have hmem : integerCausticRadiusSq Real.pi n ∈
      midpointCausticRadiusSqSet Real.pi :=
    (mem_midpointCausticRadiusSqSet_iff (ne_of_gt Real.pi_pos)).2
      ⟨hR.le, n, rfl⟩
  simpa [Real.sq_sqrt hR.le] using hmem

private theorem positive_radius_sq_mem
    (n : ℕ) :
    Real.sqrt (positiveCausticRadiusSq Real.pi n) ^ 2 ∈
      midpointCausticRadiusSqSet Real.pi := by
  have hR : 0 < positiveCausticRadiusSq Real.pi n := by
    linarith [positiveCausticRadiusSq_ge_four Real.pi_pos n]
  have hmem : positiveCausticRadiusSq Real.pi n ∈
      midpointCausticRadiusSqSet Real.pi :=
    (mem_midpointCausticRadiusSqSet_iff (ne_of_gt Real.pi_pos)).2
      ⟨hR.le, (n : ℤ), by simp [integerCausticRadiusSq_ofNat]⟩
  simpa [Real.sq_sqrt hR.le] using hmem

/-- Per-branch ambient-plane numerator convergence.  The source-space test
contribution is first identified *exactly* with the full-circle coordinate
numerator, then the existing two-variable DCT supplies the limit. -/
theorem fullCircleTestContribution_tendsto
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    (branch : PhysicalCircleBranch) :
    Tendsto (fun epsilon : ℝ => fullCircleTestContribution test epsilon branch)
      (𝓝[>] (0 : ℝ)) (𝓝 (fullCircleTestCoefficient test branch)) := by
  cases branch with
  | inl z =>
      rcases z with ⟨n, hn⟩
      have hR : 0 < integerCausticRadiusSq Real.pi n :=
        (mem_negativePhysicalPhaseFinset_iff Real.pi_pos n).mp hn |>.2
      rcases physicalIntegerCircleTubeWidth_spec Real.pi_pos n hR with
        ⟨hdelta, _hhalf, _hlattice, hmajorant_integrable, hmajorant⟩
      let r := Real.sqrt (integerCausticRadiusSq Real.pi n)
      let delta := physicalIntegerCircleTubeWidth Real.pi Real.pi_pos n
      have hr : 0 < r := Real.sqrt_pos.2 hR
      have hradius : r ^ 2 ∈ midpointCausticRadiusSqSet Real.pi := by
        simpa [r] using physical_radius_sq_mem n hR
      have hlimit := planarObservableFullCircleTubeContribution_tendsto
        (κ := Real.pi) hr (by simpa [delta] using hdelta) hradius
        test hcontinuous bound hbound hmajorant_integrable hmajorant
      apply hlimit.congr'
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hepsilon
      have hcoordinate :=
        physicalIntegerCircleSourceTubeTestContribution_eq_fullCoordinate
          Real.pi_pos hepsilon.1 n hR test hcontinuous
      simpa [fullCircleTestContribution, fullCircleTestCoefficient, r, delta] using
        hcoordinate.symm
  | inr n =>
      have hR : 0 < integerCausticRadiusSq Real.pi (n : ℤ) := by
        simpa [integerCausticRadiusSq_ofNat] using
          (show 0 < positiveCausticRadiusSq Real.pi n by
            linarith [positiveCausticRadiusSq_ge_four Real.pi_pos n])
      rcases physicalIntegerCircleTubeWidth_spec Real.pi_pos (n : ℤ) hR with
        ⟨hdelta, _hhalf, _hlattice, hmajorant_integrable, hmajorant⟩
      let r := Real.sqrt (positiveCausticRadiusSq Real.pi n)
      let delta := physicalIntegerCircleTubeWidth Real.pi Real.pi_pos (n : ℤ)
      have hr : 0 < r := by
        apply Real.sqrt_pos.2
        linarith [positiveCausticRadiusSq_ge_four Real.pi_pos n]
      have hradius : r ^ 2 ∈ midpointCausticRadiusSqSet Real.pi := by
        simpa [r] using positive_radius_sq_mem n
      have hdelta' : 0 < delta := by
        simpa [delta, r, integerCausticRadiusSq_ofNat] using hdelta
      have hmajorant_integrable' : Integrable
          (oneCirclePrelimitMajorant Real.pi r delta) volume := by
        simpa [delta, r, integerCausticRadiusSq_ofNat] using hmajorant_integrable
      have hmajorant' : ∀ {epsilon : ℝ}, epsilon ∈ Ioc (0 : ℝ) 1 →
          ∀ φ u : ℝ, |epsilon * u| ≤ delta →
            ‖rescaledOneCircleLikelihoodIntegrand Real.pi r epsilon (φ, u)‖ ≤
              oneCirclePrelimitMajorant Real.pi r delta u := by
        intro epsilon hepsilon phi u hu
        simpa [delta, r, integerCausticRadiusSq_ofNat] using
          hmajorant hepsilon phi u (by simpa [delta] using hu)
      have hlimit := planarObservableFullCircleTubeContribution_tendsto
        (κ := Real.pi) hr hdelta' hradius test hcontinuous bound hbound
        hmajorant_integrable' hmajorant'
      apply hlimit.congr'
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hepsilon
      have hcoordinate :=
        physicalIntegerCircleSourceTubeTestContribution_eq_fullCoordinate
          Real.pi_pos hepsilon.1 (n : ℤ) hR test hcontinuous
      simpa [fullCircleTestContribution, fullCircleTestCoefficient, r, delta,
        integerCausticRadiusSq_ofNat] using hcoordinate.symm

/-- A bounded ambient-plane test cannot amplify the actual source contribution
of one selected tube by more than its sup norm.  The right side is the real
Gaussian source integral, not a coordinate proxy. -/
theorem norm_physicalIntegerCircleSourceTubeTestContribution_le
    (test : (ℝ × ℝ) → ℝ) (bound : ℝ)
    (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (n : ℤ) :
    ‖physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos n epsilon‖ ≤
      bound * physicalIntegerCircleSourceTubeContribution Real.pi Real.pi_pos n epsilon := by
  let S := physicalIntegerCircleSourceTube Real.pi Real.pi_pos n
  let g := midpointRescaledDenominatorIntegrand Real.pi epsilon
  have hbound_nonneg : 0 ≤ bound :=
    le_trans (norm_nonneg _) (hbound (0, 0))
  have hg : Integrable (fun x => bound * g x)
      (standardGaussianMeasure.restrict S) := by
    exact ((integrable_midpointRescaledDenominatorIntegrand hepsilon).integrableOn).const_mul bound
  have hnonneg : ∀ x : ℝ × ℝ, 0 ≤ g x := by
    intro x
    unfold g midpointRescaledDenominatorIntegrand
    exact mul_nonneg hepsilon.le
      (additiveGaussianKernelReal_nonneg
        (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon) (by norm_num)) _ _)
  have hnorm : ∀ᵐ x ∂(standardGaussianMeasure.restrict S),
      ‖test x * g x‖ ≤ bound * g x := by
    filter_upwards with x
    calc
      ‖test x * g x‖ = ‖test x‖ * ‖g x‖ := norm_mul _ _
      _ = ‖test x‖ * g x := by rw [Real.norm_of_nonneg (hnonneg x)]
      _ ≤ bound * g x := mul_le_mul_of_nonneg_right (hbound x) (hnonneg x)
  unfold physicalIntegerCircleSourceTubeTestContribution
    physicalIntegerCircleSourceTubeContribution
  change ‖∫ x, test x * g x ∂(standardGaussianMeasure.restrict S)‖ ≤
    bound * ∫ x, g x ∂(standardGaussianMeasure.restrict S)
  calc
    ‖∫ x, test x * g x ∂(standardGaussianMeasure.restrict S)‖ ≤
        ∫ x, bound * g x ∂(standardGaussianMeasure.restrict S) :=
      MeasureTheory.norm_integral_le_of_norm_le hg hnorm
    _ = bound * ∫ x, g x ∂(standardGaussianMeasure.restrict S) :=
      MeasureTheory.integral_const_mul bound g

/-- Branchwise bounded-test domination by the established physical-circle
scalar contribution.  This is the exact estimate required to lift the scalar
summable tube majorant to planar observables. -/
theorem norm_fullCircleTestContribution_le_scalar
    (test : (ℝ × ℝ) → ℝ) (bound : ℝ)
    (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (branch : PhysicalCircleBranch) :
    ‖fullCircleTestContribution test epsilon branch‖ ≤
      bound * fullCircleContribution epsilon branch := by
  cases branch with
  | inl z =>
      rcases z with ⟨n, hn⟩
      have htest := norm_physicalIntegerCircleSourceTubeTestContribution_le
        test bound hbound hepsilon n
      have hsource := physicalIntegerCircleSourceTubeContribution_eq_coordinate_all
        Real.pi_pos hepsilon n
      simpa [fullCircleTestContribution, fullCircleContribution, hsource] using htest
  | inr n =>
      have htest := norm_physicalIntegerCircleSourceTubeTestContribution_le
        test bound hbound hepsilon (n : ℤ)
      have hsource := physicalIntegerCircleSourceTubeContribution_eq_coordinate_all
        Real.pi_pos hepsilon (n : ℤ)
      have hnat := physicalIntegerCircleTubeContribution_ofNat
        Real.pi_pos n epsilon
      simpa [fullCircleTestContribution, fullCircleContribution, hsource, hnat,
        positiveCircleContribution] using htest

/-- The scalar physical-circle majorant simultaneously controls every bounded
planar-test branch contribution.  No test-dependent tail hypothesis is added:
only the displayed sup-norm factor multiplies the already-derived geometry
majorant. -/
theorem eventually_fullCircleTestContribution_domination
    (test : (ℝ × ℝ) → ℝ) (bound : ℝ)
    (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ branch,
      ‖fullCircleTestContribution test epsilon branch‖ ≤
        bound * fullCircleMajorant branch := by
  have hbound_nonneg : 0 ≤ bound :=
    le_trans (norm_nonneg _) (hbound (0, 0))
  filter_upwards [eventually_fullCircleContribution_domination,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hscalar hepsilon branch
  have hscalar' : fullCircleContribution epsilon branch ≤ fullCircleMajorant branch := by
    rw [← Real.norm_of_nonneg (fullCircleContribution_nonneg hepsilon.1 branch)]
    exact hscalar branch
  calc
    ‖fullCircleTestContribution test epsilon branch‖ ≤
        bound * fullCircleContribution epsilon branch :=
      norm_fullCircleTestContribution_le_scalar test bound hbound hepsilon.1 branch
    _ ≤ bound * fullCircleMajorant branch :=
      mul_le_mul_of_nonneg_left hscalar' hbound_nonneg

/-- Countable Tannery assembly for a bounded continuous planar observable on
the complete physical source-tube family.  This is the first full countable
ambient-test numerator result; the remaining posterior-law work is to relate
this tube series to the complete normalized source integral. -/
theorem tsum_fullCircleTestContribution_tendsto
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∑' branch, fullCircleTestContribution test epsilon branch)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' branch, fullCircleTestCoefficient test branch)) := by
  apply tendsto_tsum_of_dominated_convergence
    (fullCircleMajorant_summable.mul_left bound)
    (fullCircleTestContribution_tendsto test hcontinuous bound hbound)
    (eventually_fullCircleTestContribution_domination test bound hbound)

/-- Test-weighted numerator on the literal measurable union of all selected
physical source tubes. -/
def physicalCausticSourceTubeTestContribution
    (test : (ℝ × ℝ) → ℝ) (epsilon : ℝ) : ℝ :=
  ∫ x in physicalCausticSourceTubeUnion Real.pi Real.pi_pos,
    test x * midpointRescaledDenominatorIntegrand Real.pi epsilon x
    ∂standardGaussianMeasure

private theorem integrable_planar_test_source_integrand
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (fun x : ℝ × ℝ =>
      test x * midpointRescaledDenominatorIntegrand Real.pi epsilon x)
      standardGaussianMeasure := by
  let g := midpointRescaledDenominatorIntegrand Real.pi epsilon
  have hbound_nonneg : 0 ≤ bound :=
    le_trans (norm_nonneg _) (hbound (0, 0))
  have hmajorant : Integrable (fun x => bound * g x) standardGaussianMeasure :=
    (integrable_midpointRescaledDenominatorIntegrand hepsilon).const_mul bound
  apply Integrable.mono' hmajorant
  · exact hcontinuous.aestronglyMeasurable.mul
      (integrable_midpointRescaledDenominatorIntegrand hepsilon).aestronglyMeasurable
  · filter_upwards with x
    have hnonneg : 0 ≤ g x := by
      unfold g midpointRescaledDenominatorIntegrand
      exact mul_nonneg hepsilon.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon) (by norm_num)) _ _)
    calc
      ‖test x * g x‖ = ‖test x‖ * ‖g x‖ := norm_mul _ _
      _ = ‖test x‖ * g x := by rw [Real.norm_of_nonneg hnonneg]
      _ ≤ bound * g x := mul_le_mul_of_nonneg_right (hbound x) hnonneg

/-- Exact countable additivity for the actual test-weighted selected source
tube union.  This establishes the source-space part of the posterior-law
numerator; reindexing this integer series to `PhysicalCircleBranch` remains a
separate, explicit step. -/
theorem physicalCausticSourceTubeTestContribution_eq_tsum_integer
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    physicalCausticSourceTubeTestContribution test epsilon =
      ∑' n : ℤ,
        physicalIntegerCircleSourceTubeTestContribution test
          Real.pi Real.pi_pos n epsilon := by
  unfold physicalCausticSourceTubeTestContribution
  apply MeasureTheory.integral_iUnion
  · exact fun n => measurableSet_physicalIntegerCircleSourceTube Real.pi_pos n
  · exact pairwise_disjoint_physicalIntegerCircleSourceTube Real.pi_pos
  · exact (integrable_planar_test_source_integrand test hcontinuous bound hbound
      hepsilon).integrableOn

private theorem physicalIntegerCircleSourceTubeTestContribution_eq_zero_of_nonphysical
    (test : (ℝ × ℝ) → ℝ) {n : ℤ}
    (hR : ¬ 0 < integerCausticRadiusSq Real.pi n) (epsilon : ℝ) :
    physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos n epsilon = 0 := by
  unfold physicalIntegerCircleSourceTubeTestContribution physicalIntegerCircleSourceTube
  simp [hR]

private theorem negNatTestContribution_eq_zero_of_not_mem
    (test : (ℝ × ℝ) → ℝ) {n : ℕ}
    (hn : n ∉ insert 0 (negativePhysicalPhaseNatFinset Real.pi Real.pi_pos))
    (epsilon : ℝ) :
    physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos
      (-(n : ℤ)) epsilon = 0 := by
  have hn0 : n ≠ 0 := by
    intro hzero
    subst n
    exact hn (Finset.mem_insert_self 0 _)
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hnnot : n ∉ negativePhysicalPhaseNatFinset Real.pi Real.pi_pos := by
    intro hmem
    exact hn (Finset.mem_insert_of_mem hmem)
  have hR : ¬ 0 < integerCausticRadiusSq Real.pi (-(n : ℤ)) := by
    intro hR
    have hzmem : (-(n : ℤ)) ∈ negativePhysicalPhaseFinset Real.pi Real.pi_pos :=
      (mem_negativePhysicalPhaseFinset_iff Real.pi_pos (-(n : ℤ))).mpr
        ⟨by
          have hnposZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hnpos
          omega, hR⟩
    apply hnnot
    rw [negativePhysicalPhaseNatFinset, Finset.mem_image]
    exact ⟨-(n : ℤ), hzmem, by simp⟩
  exact physicalIntegerCircleSourceTubeTestContribution_eq_zero_of_nonphysical
    test hR epsilon

private theorem summable_physicalIntegerCircleSourceTubeTestContribution_negNat
    (test : (ℝ × ℝ) → ℝ) (epsilon : ℝ) :
    Summable (fun n : ℕ =>
      physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos
        (-(n : ℤ)) epsilon) := by
  apply summable_of_hasFiniteSupport
  exact (Finset.finite_toSet
    (insert 0 (negativePhysicalPhaseNatFinset Real.pi Real.pi_pos))).subset
      (fun n hnSupport => by
        by_contra hn
        exact hnSupport (negNatTestContribution_eq_zero_of_not_mem test hn epsilon))

private theorem summable_physicalIntegerCircleSourceTubeTestContribution_ofNat
    (test : (ℝ × ℝ) → ℝ) (bound : ℝ)
    (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : epsilon ∈ Ioc (0 : ℝ) 1) :
    Summable (fun n : ℕ =>
      physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos
        (n : ℤ) epsilon) := by
  have hbound_nonneg : 0 ≤ bound :=
    le_trans (norm_nonneg _) (hbound (0, 0))
  have hbase : Summable (fun n : ℕ =>
      bound * physicalCircleFullPhaseMajorant Real.pi (n : ℤ)) :=
    (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos).mul_left bound
  apply Summable.of_norm_bounded hbase
  intro n
  have htest := norm_physicalIntegerCircleSourceTubeTestContribution_le
    test bound hbound hepsilon.1 (n : ℤ)
  have hsource := physicalIntegerCircleSourceTubeContribution_eq_coordinate_all
    Real.pi_pos hepsilon.1 (n : ℤ)
  have hcoordinate := physicalIntegerCircleTubeContribution_ofNat
    Real.pi_pos n epsilon
  have hnonneg : 0 ≤ positiveCirclePhysicalTubeContribution Real.pi Real.pi_pos n epsilon :=
    positiveCircleContribution_nonneg hepsilon.1 n
  have hscalar : positiveCirclePhysicalTubeContribution Real.pi Real.pi_pos n epsilon ≤
      physicalCircleFullPhaseMajorant Real.pi (n : ℤ) := by
    rw [← Real.norm_of_nonneg hnonneg]
    exact norm_positiveCirclePhysicalTubeContribution_le Real.pi_pos n hepsilon
  calc
    ‖physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos
        (n : ℤ) epsilon‖ ≤
        bound * physicalIntegerCircleSourceTubeContribution Real.pi Real.pi_pos
          (n : ℤ) epsilon := htest
    _ = bound * positiveCirclePhysicalTubeContribution Real.pi Real.pi_pos n epsilon := by
      rw [hsource, hcoordinate]
    _ ≤ bound * physicalCircleFullPhaseMajorant Real.pi (n : ℤ) :=
      mul_le_mul_of_nonneg_left hscalar hbound_nonneg

private theorem negativePhysicalSourceTubeTestTotal_eq_sum_negNat
    (test : (ℝ × ℝ) → ℝ) (epsilon : ℝ) :
    (∑ z ∈ negativePhysicalPhaseFinset Real.pi Real.pi_pos,
      physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos z epsilon) =
      ∑ n ∈ negativePhysicalPhaseNatFinset Real.pi Real.pi_pos,
        physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos
          (-(n : ℤ)) epsilon := by
  apply Finset.sum_bij (fun z _ => z.natAbs)
  · intro z hz
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have hz₁le := ((mem_negativePhysicalPhaseFinset_iff Real.pi_pos z₁).mp hz₁).1.le
    have hz₂le := ((mem_negativePhysicalPhaseFinset_iff Real.pi_pos z₂).mp hz₂).1.le
    have hcast₁ := Int.ofNat_natAbs_of_nonpos hz₁le
    have hcast₂ := Int.ofNat_natAbs_of_nonpos hz₂le
    rw [heq] at hcast₁
    omega
  · intro n hn
    rw [negativePhysicalPhaseNatFinset, Finset.mem_image] at hn
    rcases hn with ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · intro z hz
    have hzle : z ≤ 0 :=
      ((mem_negativePhysicalPhaseFinset_iff Real.pi_pos z).mp hz).1.le
    have hcast := Int.ofNat_natAbs_of_nonpos hzle
    congr 2
    omega

private theorem tsum_negativeIntegerCircleSourceTubeTestContribution_eq
    (test : (ℝ × ℝ) → ℝ) (epsilon : ℝ) :
    (∑' n : ℕ,
      physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos
        (-(n : ℤ)) epsilon) =
      physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos 0 epsilon +
        ∑ z ∈ negativePhysicalPhaseFinset Real.pi Real.pi_pos,
          physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos z epsilon := by
  rw [tsum_eq_sum (fun n hn =>
    negNatTestContribution_eq_zero_of_not_mem test hn epsilon)]
  rw [Finset.sum_insert
    (zero_not_mem_negativePhysicalPhaseNatFinset Real.pi_pos)]
  rw [negativePhysicalSourceTubeTestTotal_eq_sum_negNat test epsilon]
  simp

/-- Exact reindexing of the integer-labelled source-tube test series to the
complete physical branch type.  The finite strictly negative prefix and the
nonnegative tail are both retained, and the zero phase is counted once. -/
theorem tsum_physicalIntegerCircleSourceTubeTestContribution_eq_fullCircleTest
    (test : (ℝ × ℝ) → ℝ) (bound : ℝ)
    (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : epsilon ∈ Ioc (0 : ℝ) 1) :
    (∑' n : ℤ,
      physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos n epsilon) =
      ∑' branch, fullCircleTestContribution test epsilon branch := by
  let f : ℤ → ℝ := fun n =>
    physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos n epsilon
  have hpos : Summable (fun n : ℕ => f (n : ℤ)) := by
    simpa [f] using
      summable_physicalIntegerCircleSourceTubeTestContribution_ofNat
        test bound hbound hepsilon
  have hneg : Summable (fun n : ℕ => f (-(n : ℤ))) := by
    simpa [f] using
      summable_physicalIntegerCircleSourceTubeTestContribution_negNat test epsilon
  have hnegEq := tsum_negativeIntegerCircleSourceTubeTestContribution_eq test epsilon
  change (∑' n : ℕ, f (-(n : ℤ))) =
      f 0 + ∑ z ∈ negativePhysicalPhaseFinset Real.pi Real.pi_pos, f z at hnegEq
  let g : PhysicalCircleBranch → ℝ := fullCircleTestContribution test epsilon
  have hleft : Summable (g ∘ Sum.inl) := Summable.of_finite
  have hright : Summable (g ∘ Sum.inr) := by
    simpa [Function.comp_def, g, f, fullCircleTestContribution] using hpos
  have hsum : HasSum g
      ((∑' z, g (Sum.inl z)) + ∑' n, g (Sum.inr n)) :=
    hleft.hasSum.sum hright.hasSum
  rw [show (∑' n : ℤ,
      physicalIntegerCircleSourceTubeTestContribution test Real.pi Real.pi_pos n epsilon) =
    ∑' n : ℤ, f n by rfl]
  rw [hpos.tsum_of_nat_of_neg hneg, hnegEq]
  calc
    (∑' n : ℕ, f (n : ℤ)) +
        (f 0 + ∑ z ∈ negativePhysicalPhaseFinset Real.pi Real.pi_pos, f z) - f 0 =
        (∑ z ∈ negativePhysicalPhaseFinset Real.pi Real.pi_pos, f z) +
          ∑' n : ℕ, f (n : ℤ) := by ring
    _ = (∑' z, g (Sum.inl z)) + ∑' n, g (Sum.inr n) := by
      have hleftsum :
          (∑' z : ↥(negativePhysicalPhaseFinset Real.pi Real.pi_pos),
            g (Sum.inl z)) =
          ∑ z : ↥(negativePhysicalPhaseFinset Real.pi Real.pi_pos),
            g (Sum.inl z) := by
        exact tsum_fintype
          (f := fun z : ↥(negativePhysicalPhaseFinset Real.pi Real.pi_pos) =>
            g (Sum.inl z))
      have hsort :
          (∑ z ∈ negativePhysicalPhaseFinset Real.pi Real.pi_pos, f z) =
          ∑ z : ↥(negativePhysicalPhaseFinset Real.pi Real.pi_pos), f z.1 :=
        (Finset.sum_coe_sort
          (negativePhysicalPhaseFinset Real.pi Real.pi_pos) f).symm
      rw [hleftsum]
      rw [hsort]
      change (∑ z : ↥(negativePhysicalPhaseFinset Real.pi Real.pi_pos), f z.1) +
          ∑' n : ℕ, f (n : ℤ) =
        (∑ z : ↥(negativePhysicalPhaseFinset Real.pi Real.pi_pos),
          g (Sum.inl z)) + ∑' n : ℕ, g (Sum.inr n)
      rfl
    _ = ∑' branch, fullCircleTestContribution test epsilon branch := by
      simpa [g] using hsum.tsum_eq.symm

/-- The literal selected source-tube union is exactly the complete reindexed
physical branch test series at every small positive noise level. -/
theorem physicalCausticSourceTubeTestContribution_eq_fullCircleTestSeries
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : epsilon ∈ Ioc (0 : ℝ) 1) :
    physicalCausticSourceTubeTestContribution test epsilon =
      ∑' branch, fullCircleTestContribution test epsilon branch := by
  rw [physicalCausticSourceTubeTestContribution_eq_tsum_integer
    test hcontinuous bound hbound hepsilon.1]
  exact tsum_physicalIntegerCircleSourceTubeTestContribution_eq_fullCircleTest
    test bound hbound hepsilon

/-- The actual measurable selected-source-tube numerator has a countable
ambient-plane test limit.  Unlike the earlier scalar tube theorem, this
statement is about the literal source integral for every bounded continuous
planar test. -/
theorem physicalCausticSourceTubeTestContribution_tendsto
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound) :
    Tendsto (physicalCausticSourceTubeTestContribution test)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' branch, fullCircleTestCoefficient test branch)) := by
  apply (tsum_fullCircleTestContribution_tendsto test hcontinuous bound hbound).congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hepsilon
  exact (physicalCausticSourceTubeTestContribution_eq_fullCircleTestSeries
    test hcontinuous bound hbound hepsilon).symm

/-- Rescaled full posterior numerator for an ambient-plane test. -/
def fullPlanarTestContribution
    (test : (ℝ × ℝ) → ℝ) (epsilon : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ,
    test x * midpointRescaledDenominatorIntegrand Real.pi epsilon x
    ∂standardGaussianMeasure

/-- Positivity is retained at the full source numerator level.  It is the
order property needed to show that the limiting test functional is positive,
not merely normalized on the constant test. -/
theorem fullPlanarTestContribution_nonneg
    (test : (ℝ × ℝ) → ℝ) (htest_nonneg : ∀ x, 0 ≤ test x)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 ≤ fullPlanarTestContribution test epsilon := by
  unfold fullPlanarTestContribution
  apply integral_nonneg_of_ae
  filter_upwards with x
  exact mul_nonneg (htest_nonneg x)
    (midpointRescaledDenominatorIntegrand_nonneg hepsilon x)

/-- Exact posterior numerator split into the measurable selected source-tube
union and its retained complement. -/
theorem fullPlanarTestContribution_eq_tube_add_complement
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    fullPlanarTestContribution test epsilon =
      physicalCausticSourceTubeTestContribution test epsilon +
        fullCircleComplementTestContribution test epsilon := by
  have hInt := integrable_planar_test_source_integrand
    test hcontinuous bound hbound hepsilon
  have hsplit := MeasureTheory.setIntegral_union
    (Set.disjoint_sdiff_right)
    (measurableSet_physicalCausticSourceTubeComplement Real.pi_pos)
    hInt.integrableOn hInt.integrableOn
  simpa [fullPlanarTestContribution, physicalCausticSourceTubeTestContribution,
    fullCircleComplementTestContribution, physicalCausticSourceTubeComplement,
    physicalCausticSourceTubeUnion] using hsplit

/-- **Full ambient-plane numerator limit for the radial witness.**  Both the
countable selected-tube family and the non-tube complement are retained in the
proof.  This is not a coordinate-only or branch-label-only statement. -/
theorem fullPlanarTestContribution_tendsto
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound) :
    Tendsto (fullPlanarTestContribution test)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' branch, fullCircleTestCoefficient test branch)) := by
  have htube := physicalCausticSourceTubeTestContribution_tendsto
    test hcontinuous bound hbound
  have hcomplement := fullCircleComplementTestContribution_tendsto_zero
    test bound hbound
  have hsum : Tendsto (fun epsilon : ℝ =>
      physicalCausticSourceTubeTestContribution test epsilon +
        fullCircleComplementTestContribution test epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' branch, fullCircleTestCoefficient test branch)) := by
    simpa using htube.add hcomplement
  apply hsum.congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hepsilon
  exact (fullPlanarTestContribution_eq_tube_add_complement
    test hcontinuous bound hbound hepsilon.1).symm

/-- Positivity of the explicit limiting circle-mixture functional follows
from the full source posterior calculation.  This avoids treating a
normalized signed series as if it were automatically a probability law. -/
theorem tsum_fullCircleTestCoefficient_nonneg
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    (htest_nonneg : ∀ x, 0 ≤ test x) :
    0 ≤ ∑' branch, fullCircleTestCoefficient test branch := by
  have hlimit := (fullPlanarTestContribution_tendsto test hcontinuous bound hbound).neg
  have hnonpos : - (∑' branch, fullCircleTestCoefficient test branch) ≤ 0 := by
    apply le_of_tendsto hlimit
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact neg_nonpos.mpr (fullPlanarTestContribution_nonneg test htest_nonneg hepsilon)
  linarith

/-- For the constant-one test, the full ambient numerator is exactly the
same rescaled physical quantity as the posterior denominator.  This keeps
normalization in source space rather than inferring it from branch labels. -/
theorem fullPlanarTestContribution_one_tendsto :
    Tendsto (fullPlanarTestContribution (fun _ : ℝ × ℝ => (1 : ℝ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos)) := by
  apply epsilon_mul_posteriorDenominatorReal_tendsto_existingLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hsource := integral_midpointRescaledDenominatorIntegrand_eq_posteriorDenominator
    (κ := Real.pi) hepsilon
  simpa [fullPlanarTestContribution] using hsource.symm

/-- The limiting bounded-continuous functional maps the constant-one test to
the physical normalizing mass.  Together with the next corollary, this checks
that the radial limiting functional is normalized before it is described as a
posterior-law limit. -/
theorem tsum_fullCircleTestCoefficient_one_eq_fullPhysicalIntegerPhaseTubeLimit :
    (∑' branch, fullCircleTestCoefficient (fun _ : ℝ × ℝ => (1 : ℝ)) branch) =
      fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos := by
  have hbound : ∀ x : ℝ × ℝ, ‖(1 : ℝ)‖ ≤ (1 : ℝ) := by
    intro x
    norm_num
  have htest := fullPlanarTestContribution_tendsto
    (fun _ : ℝ × ℝ => (1 : ℝ)) continuous_const 1 hbound
  exact tendsto_nhds_unique htest fullPlanarTestContribution_one_tendsto

/-- Normalization of the explicit countable circle-mixture functional for
the constant-one test. -/
theorem normalizedFullCircleTestCoefficient_one :
    (∑' branch, fullCircleTestCoefficient (fun _ : ℝ × ℝ => (1 : ℝ)) branch) /
      fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos = 1 := by
  rw [tsum_fullCircleTestCoefficient_one_eq_fullPhysicalIntegerPhaseTubeLimit]
  exact div_self (ne_of_gt fullPhysicalIntegerPhaseTubeLimit_pi_pos)

/-- Rescaled posterior expectation of an ambient-plane test at the midpoint
caustic observation.  The common positive factor `epsilon` has been retained
in both numerator and denominator so this is the actual posterior quotient,
not an independently normalized tube proxy. -/
def midpointPosteriorTestExpectation
    (test : (ℝ × ℝ) → ℝ) (epsilon : ℝ) : ℝ :=
  fullPlanarTestContribution test epsilon /
    (epsilon * posteriorDenominatorReal Real.pi (epsilon ^ 2)
      (1 / 2 : ℝ) 0)

/-- **Bounded-continuous posterior-law test theorem for the full radial
witness.**  Every bounded continuous planar test has its actual full posterior
quotient converge to the explicit countable circle-mixture functional.  The
proof uses the full source numerator, exact countable tube reassembly, a
vanishing complement, and the independently positive full denominator limit. -/
theorem midpointPosteriorTestExpectation_tendsto
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound) :
    Tendsto (midpointPosteriorTestExpectation test)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑' branch, fullCircleTestCoefficient test branch) /
        fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos)) := by
  have hnum := fullPlanarTestContribution_tendsto test hcontinuous bound hbound
  have hden := epsilon_mul_posteriorDenominatorReal_tendsto_existingLimit
  have hdenpos : fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos ≠ 0 :=
    ne_of_gt fullPhysicalIntegerPhaseTubeLimit_pi_pos
  change Tendsto (fun epsilon : ℝ =>
      fullPlanarTestContribution test epsilon /
        (epsilon * posteriorDenominatorReal Real.pi (epsilon ^ 2)
          (1 / 2 : ℝ) 0))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑' branch, fullCircleTestCoefficient test branch) /
        fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos))
  exact hnum.div hden hdenpos

end

end VPSP.P1PlanarPosteriorLaw

#print axioms VPSP.P1PlanarPosteriorLaw.fullCircleTestContribution_tendsto
#print axioms VPSP.P1PlanarPosteriorLaw.norm_physicalIntegerCircleSourceTubeTestContribution_le
#print axioms VPSP.P1PlanarPosteriorLaw.norm_fullCircleTestContribution_le_scalar
#print axioms VPSP.P1PlanarPosteriorLaw.eventually_fullCircleTestContribution_domination
#print axioms VPSP.P1PlanarPosteriorLaw.tsum_fullCircleTestContribution_tendsto
#print axioms VPSP.P1PlanarPosteriorLaw.physicalCausticSourceTubeTestContribution_eq_tsum_integer
#print axioms VPSP.P1PlanarPosteriorLaw.tsum_physicalIntegerCircleSourceTubeTestContribution_eq_fullCircleTest
#print axioms VPSP.P1PlanarPosteriorLaw.physicalCausticSourceTubeTestContribution_eq_fullCircleTestSeries
#print axioms VPSP.P1PlanarPosteriorLaw.physicalCausticSourceTubeTestContribution_tendsto
#print axioms VPSP.P1PlanarPosteriorLaw.fullPlanarTestContribution_tendsto
#print axioms VPSP.P1PlanarPosteriorLaw.fullPlanarTestContribution_nonneg
#print axioms VPSP.P1PlanarPosteriorLaw.tsum_fullCircleTestCoefficient_nonneg
#print axioms VPSP.P1PlanarPosteriorLaw.fullPlanarTestContribution_one_tendsto
#print axioms VPSP.P1PlanarPosteriorLaw.tsum_fullCircleTestCoefficient_one_eq_fullPhysicalIntegerPhaseTubeLimit
#print axioms VPSP.P1PlanarPosteriorLaw.normalizedFullCircleTestCoefficient_one
#print axioms VPSP.P1PlanarPosteriorLaw.midpointPosteriorTestExpectation_tendsto
