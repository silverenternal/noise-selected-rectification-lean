import Research.NoiseSelectedRectification.P1RadialCircleBranchLaw
import Research.NoiseSelectedRectification.P1ActualPosteriorAssembly
import Research.NoiseSelectedRectification.RadialTwistMidpointCausticTubePolarBridge
import Research.NoiseSelectedRectification.RadialTwistMidpointAdaptiveTubeSeries

/-!
# The complete physical radial tube branch law

The positive-tail result in `P1RadialCircleBranchLaw` is enough to exhibit a
genuinely noncompact countable fibre, but an actual radial fibre also has a
finite negative-phase prefix.  This file puts both pieces on one countable
branch space and proves total-variation convergence of their *physical tube*
posterior law.

The theorem is intentionally not called a planar posterior theorem.  The
source-tube series is an exact measurable part of the planar likelihood, but
identifying its normalization with the full planar posterior still requires a
bounded-Lipschitz numerator theorem for the remaining low-energy region.
-/

namespace VPSP.P1FullRadialTubeLaw

open Filter Topology MeasureTheory Set
open VPSP.CountableStratifiedGaussianPosteriorSelection
open VPSP.P1CountablePosteriorLaw
open VPSP.P1RadialCircleBranchLaw
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistMidpointOneCircleAngularLift
open VPSP.RadialTwistMidpointCircleSeriesTannery
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.RadialTwistMidpointCausticTubePolarBridge
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistMidpointAdaptiveTubeSeries
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistOUContractedMap

noncomputable section

/-- Every physical circle is represented exactly once: the finite strictly
negative prefix uses its physical integer label and the infinite nonnegative
tail uses `ℕ`.  In particular, the zero phase is not duplicated. -/
abbrev PhysicalCircleBranch : Type :=
  (↥(negativePhysicalPhaseFinset Real.pi Real.pi_pos) ⊕ ℕ)

/-- Exact normal-profile coefficient of a physical circle branch. -/
def fullCircleCoefficient : PhysicalCircleBranch → ℝ
  | .inl z => oneCircleFullTubeCoefficient Real.pi
      (Real.sqrt (integerCausticRadiusSq Real.pi z.1))
  | .inr n => positiveCircleCoefficient n

/-- Actual finite-noise contribution of the same physical circle branch. -/
def fullCircleContribution (epsilon : ℝ) : PhysicalCircleBranch → ℝ
  | .inl z => physicalIntegerCircleTubeContribution Real.pi Real.pi_pos z.1 epsilon
  | .inr n => positiveCircleContribution epsilon n

theorem fullCircleCoefficient_pos (branch : PhysicalCircleBranch) :
    0 < fullCircleCoefficient branch := by
  cases branch with
  | inl z =>
      rcases z with ⟨n, hn⟩
      have hR : 0 < integerCausticRadiusSq Real.pi n :=
        (mem_negativePhysicalPhaseFinset_iff Real.pi_pos n).mp hn |>.2
      unfold fullCircleCoefficient oneCircleFullTubeCoefficient
        oneCircleFullNormalCoefficient
      have hr : 0 < Real.sqrt (integerCausticRadiusSq Real.pi n) :=
        Real.sqrt_pos.2 hR
      positivity
  | inr n =>
      simpa [fullCircleCoefficient] using positiveCircleCoefficient_pos n

/-- The finite negative prefix is harmless only because it is genuinely
finite; the infinite nonnegative branch tail is controlled by its retained
Gaussian phase-radius factor. -/
theorem fullCircleCoefficient_summable : Summable fullCircleCoefficient := by
  apply Summable.sum
  · exact Summable.of_finite
  · simpa [Function.comp_def, fullCircleCoefficient] using
      positiveCircleCoefficient_summable

/-- Homogeneous codimension data for all physical midpoint-caustic circles. -/
def fullCircleData : CountableStratifiedData PhysicalCircleBranch where
  minimumCodimension := 1
  codimension := fun _ => 1
  coefficient := fullCircleCoefficient
  minimum_le := fun _ => le_rfl
  minimum_attained := ⟨Sum.inr 0, rfl⟩
  coefficient_pos := fullCircleCoefficient_pos
  leading_summable := fullCircleCoefficient_summable

theorem fullCircleContribution_tendsto (branch : PhysicalCircleBranch) :
    Tendsto (fun epsilon : ℝ => fullCircleContribution epsilon branch)
      (𝓝[>] (0 : ℝ))
      (𝓝 (tanneryBranchLimit fullCircleData branch)) := by
  cases branch with
  | inl z =>
      rcases z with ⟨n, hn⟩
      have hR : 0 < integerCausticRadiusSq Real.pi n :=
        (mem_negativePhysicalPhaseFinset_iff Real.pi_pos n).mp hn |>.2
      simpa [fullCircleContribution, fullCircleData, fullCircleCoefficient,
        tanneryBranchLimit] using
        (physicalIntegerCircleTubeContribution_tendsto Real.pi_pos n hR)
  | inr n =>
      simpa [fullCircleContribution, fullCircleData, fullCircleCoefficient,
        positiveCircleContribution, positiveCircleCoefficient,
        tanneryBranchLimit] using
        (positiveCirclePhysicalTubeContribution_tendsto Real.pi_pos n)

/-- A summable phase majorant for the complete physical branch space.  Its
negative component has finite support; its nonnegative component is the
radius-derived Gaussian majorant from the actual tube calculation. -/
def fullCircleMajorant : PhysicalCircleBranch → ℝ
  | .inl z => 2 * fullCircleCoefficient (Sum.inl z)
  | .inr n => physicalCircleFullPhaseMajorant Real.pi (n : ℤ)

theorem fullCircleMajorant_summable : Summable fullCircleMajorant := by
  apply Summable.sum
  · exact Summable.of_finite
  · simpa [Function.comp_def, fullCircleMajorant] using
      (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos)

/-- At a fixed positive noise scale, the complete physical-circle branch
series is summable.  The finite negative component needs no tail estimate;
the nonnegative component uses the same actual Gaussian tube majorant as the
small-noise theorem. -/
theorem fullCircleContribution_summable
    {epsilon : ℝ} (hepsilon : epsilon ∈ Ioc (0 : ℝ) 1) :
    Summable (fullCircleContribution epsilon) := by
  apply Summable.sum
  · exact Summable.of_finite
  · apply (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos).of_norm_bounded
    intro n
    simpa [Function.comp_def, fullCircleContribution, positiveCircleContribution] using
      norm_positiveCirclePhysicalTubeContribution_le Real.pi_pos n hepsilon

/-- Exact finite-noise reassembly: summing the reindexed physical branch
space gives the established finite-prefix plus infinite-tail tube series.
No limit, posterior quotient, or non-tube estimate is used here. -/
theorem tsum_fullCircleContribution_eq_fullPhysicalTubeSeries
    {epsilon : ℝ} (hepsilon : epsilon ∈ Ioc (0 : ℝ) 1) :
    (∑' branch, fullCircleContribution epsilon branch) =
      fullPhysicalIntegerPhaseTubeSeries Real.pi Real.pi_pos epsilon := by
  let f : PhysicalCircleBranch → ℝ := fullCircleContribution epsilon
  have hleft : Summable (f ∘ Sum.inl) := Summable.of_finite
  have hright' : Summable (f ∘ Sum.inr) := by
    apply (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos).of_norm_bounded
    intro n
    simpa [f, Function.comp_def, fullCircleContribution, positiveCircleContribution] using
      norm_positiveCirclePhysicalTubeContribution_le Real.pi_pos n hepsilon
  have hsum : HasSum f
      ((∑' z, f (Sum.inl z)) + ∑' n, f (Sum.inr n)) :=
    hleft.hasSum.sum hright'.hasSum
  calc
    (∑' branch, fullCircleContribution epsilon branch) =
        (∑' z, f (Sum.inl z)) + ∑' n, f (Sum.inr n) := by
          simpa [f] using hsum.tsum_eq
    _ = (∑ z ∈ negativePhysicalPhaseFinset Real.pi Real.pi_pos,
        physicalIntegerCircleTubeContribution Real.pi Real.pi_pos z epsilon) +
        ∑' n : ℕ, positiveCirclePhysicalTubeContribution Real.pi Real.pi_pos n epsilon := by
          rw [tsum_fintype]
          change (∑ z : ↥(negativePhysicalPhaseFinset Real.pi Real.pi_pos),
              physicalIntegerCircleTubeContribution Real.pi Real.pi_pos z.1 epsilon) +
              ∑' n : ℕ, positiveCirclePhysicalTubeContribution Real.pi Real.pi_pos n epsilon = _
          congr 1
          exact Finset.sum_coe_sort
            (negativePhysicalPhaseFinset Real.pi Real.pi_pos)
            (fun z : ℤ =>
              physicalIntegerCircleTubeContribution Real.pi Real.pi_pos z epsilon)
    _ = fullPhysicalIntegerPhaseTubeSeries Real.pi Real.pi_pos epsilon := rfl

/-- The reindexed branch total is the actual measurable source-tube mass in
the planar posterior integral, at every positive noise scale. -/
theorem tsum_fullCircleContribution_eq_physicalCausticSourceTubeSeries
    {epsilon : ℝ} (hepsilon : epsilon ∈ Ioc (0 : ℝ) 1) :
    (∑' branch, fullCircleContribution epsilon branch) =
      physicalCausticSourceTubeSeries Real.pi Real.pi_pos epsilon := by
  calc
    (∑' branch, fullCircleContribution epsilon branch) =
        fullPhysicalIntegerPhaseTubeSeries Real.pi Real.pi_pos epsilon :=
      tsum_fullCircleContribution_eq_fullPhysicalTubeSeries hepsilon
    _ = physicalCausticSourceTubeSeries Real.pi Real.pi_pos epsilon :=
      (physicalCausticSourceTubeSeries_eq_fullPhysicalIntegerPhaseTubeSeries
        Real.pi_pos hepsilon).symm

/-- The total physical-circle tube mass has the same finite nonzero limit as
the complete rescaled posterior denominator.  This closes the *scalar*
complement gate for the radial witness: whatever lies outside the selected
source tubes has vanishing rescaled mass.  It does not control a general test
numerator inside each tube. -/
theorem tsum_fullCircleContribution_tendsto_existingLimit :
    Tendsto (fun epsilon : ℝ => ∑' branch, fullCircleContribution epsilon branch)
      (𝓝[>] (0 : ℝ))
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos)) := by
  apply (fullPhysicalIntegerPhaseTubeSeries_tendsto Real.pi_pos).congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hepsilon
  exact (tsum_fullCircleContribution_eq_fullPhysicalTubeSeries hepsilon).symm

/-- The remaining scalar complement is asymptotically zero after the exact
caustic normalization.  This follows by subtracting two independently proved
limits of the same actual posterior quantity; it is not an assumption that
the selected tubes exhaust the plane. -/
theorem fullCircleContribution_sub_rescaledPosteriorDenominator_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      (∑' branch, fullCircleContribution epsilon branch) -
        epsilon * posteriorDenominatorReal Real.pi (epsilon ^ 2) (1 / 2 : ℝ) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa using tsum_fullCircleContribution_tendsto_existingLimit.sub
    epsilon_mul_posteriorDenominatorReal_tendsto_existingLimit

/-- The explicit non-tube scalar contribution of the actual planar source
integral.  Naming it prevents the scalar complement from being silently
discarded when the branch law is normalized. -/
def fullCircleComplementContribution (epsilon : ℝ) : ℝ :=
  ∫ x in physicalCausticSourceTubeComplement Real.pi Real.pi_pos,
    midpointRescaledDenominatorIntegrand Real.pi epsilon x
    ∂standardGaussianMeasure

theorem midpointRescaledDenominatorIntegrand_nonneg
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (x : ℝ × ℝ) :
    0 ≤ midpointRescaledDenominatorIntegrand Real.pi epsilon x := by
  unfold midpointRescaledDenominatorIntegrand
  exact mul_nonneg hepsilon.le
    (additiveGaussianKernelReal_nonneg
      (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon)
        (by norm_num)) _ _)

/-- The actual non-tube scalar mass vanishes under the same rescaling as the
posterior denominator.  The proof uses the exact measurable decomposition and
the independently established tube and full-denominator limits. -/
theorem fullCircleComplementContribution_tendsto_zero :
    Tendsto fullCircleComplementContribution (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htotal := integral_midpointRescaledDenominatorIntegrand_tendsto_existingLimit
  have htube := tsum_fullCircleContribution_tendsto_existingLimit
  have hdiff : Tendsto (fun epsilon : ℝ =>
      (∫ x, midpointRescaledDenominatorIntegrand Real.pi epsilon x
        ∂standardGaussianMeasure) -
        ∑' branch, fullCircleContribution epsilon branch)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using htotal.sub htube
  apply hdiff.congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hepsilon
  have hsplit := integral_univ_eq_sourceTubeSeries_add_complement Real.pi_pos hepsilon.1
  have hbridge := tsum_fullCircleContribution_eq_physicalCausticSourceTubeSeries hepsilon
  unfold fullCircleComplementContribution
  rw [hbridge]
  linarith

/-- The complement contribution of a bounded test function.  This is the
part of the bounded-Lipschitz posterior argument that follows from scalar
exhaustion alone; the within-tube replacement by the limiting circle value is
the distinct remaining analytic obligation. -/
def fullCircleComplementTestContribution
    (test : (ℝ × ℝ) → ℝ) (epsilon : ℝ) : ℝ :=
  ∫ x in physicalCausticSourceTubeComplement Real.pi Real.pi_pos,
    test x * midpointRescaledDenominatorIntegrand Real.pi epsilon x
    ∂standardGaussianMeasure

/-- A bounded test function cannot retain mass in the explicit non-tube
complement.  No continuity assumption is needed for this complement bound. -/
theorem norm_fullCircleComplementTestContribution_le
    (test : (ℝ × ℝ) → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ‖fullCircleComplementTestContribution test epsilon‖ ≤
      bound * fullCircleComplementContribution epsilon := by
  exact VPSP.P1ActualPosteriorAssembly.norm_setIntegral_test_mul_le_scalarComplement
    standardGaussianMeasure (physicalCausticSourceTubeComplement Real.pi Real.pi_pos) test
    (midpointRescaledDenominatorIntegrand Real.pi epsilon) bound hbound
    (midpointRescaledDenominatorIntegrand_nonneg hepsilon)
    (integrable_midpointRescaledDenominatorIntegrand hepsilon).integrableOn

/-- Every globally bounded test function has vanishing contribution from the
actual non-tube region.  Thus the remaining obstacle to the planar
bounded-Lipschitz theorem is localized: replace the test function inside the
physical tubes by its limiting circle restriction, with a summable error. -/
theorem fullCircleComplementTestContribution_tendsto_zero
    (test : (ℝ × ℝ) → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound) :
    Tendsto (fullCircleComplementTestContribution test)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  change Tendsto (fun epsilon : ℝ =>
    ∫ x in physicalCausticSourceTubeComplement Real.pi Real.pi_pos,
      test x * midpointRescaledDenominatorIntegrand Real.pi epsilon x
      ∂standardGaussianMeasure) (𝓝[>] (0 : ℝ)) (𝓝 0)
  exact VPSP.P1ActualPosteriorAssembly.setIntegral_test_mul_tendsto_zero_of_scalarComplement
    standardGaussianMeasure
    (fun _epsilon => physicalCausticSourceTubeComplement Real.pi Real.pi_pos)
    test (fun epsilon => midpointRescaledDenominatorIntegrand Real.pi epsilon) bound hbound
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon x
      exact midpointRescaledDenominatorIntegrand_nonneg hepsilon x)
    (by
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hepsilon
      exact (integrable_midpointRescaledDenominatorIntegrand hepsilon.1).integrableOn)
    (by
      change Tendsto fullCircleComplementContribution (𝓝[>] (0 : ℝ)) (𝓝 0)
      exact fullCircleComplementContribution_tendsto_zero)

/-- Every physical circle-tube contribution is nonnegative at positive
noise.  The strict radius guard is retained explicitly, so nonphysical phases
contribute exactly zero rather than being silently omitted. -/
theorem physicalIntegerCircleContribution_nonneg
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (n : ℤ) :
    0 ≤ physicalIntegerCircleTubeContribution Real.pi Real.pi_pos n epsilon := by
  by_cases hR : 0 < integerCausticRadiusSq Real.pi n
  · rw [physicalIntegerCircleTubeContribution, if_pos hR]
    unfold fullAngularPhysicalTubeContribution
    apply integral_nonneg_of_ae
    filter_upwards with phi
    unfold physicalTubeNormalContribution
    apply integral_nonneg_of_ae
    filter_upwards with u
    unfold physicalTubeNormalIntegrand
    by_cases hu : u ∈ physicalRescaledNormalSet
        (physicalIntegerCircleTubeWidth Real.pi Real.pi_pos n) epsilon
    · rw [Set.indicator_of_mem hu]
      exact rescaledOneCircleLikelihoodIntegrand_nonneg hepsilon _ phi u
    · rw [Set.indicator_of_notMem hu]
      exact le_rfl
  · simp [physicalIntegerCircleTubeContribution, hR]

theorem fullCircleContribution_nonneg
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (branch : PhysicalCircleBranch) :
    0 ≤ fullCircleContribution epsilon branch := by
  cases branch with
  | inl z =>
      simpa [fullCircleContribution] using
        physicalIntegerCircleContribution_nonneg hepsilon z.1
  | inr n =>
      simpa [fullCircleContribution] using positiveCircleContribution_nonneg hepsilon n

private theorem eventually_negativeCircleContribution_le_majorant
    (n : ℤ) (hn : n ∈ negativePhysicalPhaseFinset Real.pi Real.pi_pos) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖physicalIntegerCircleTubeContribution Real.pi Real.pi_pos n epsilon‖ ≤
        2 * oneCircleFullTubeCoefficient Real.pi
          (Real.sqrt (integerCausticRadiusSq Real.pi n)) := by
  have hR : 0 < integerCausticRadiusSq Real.pi n :=
    (mem_negativePhysicalPhaseFinset_iff Real.pi_pos n).mp hn |>.2
  have hcoeff : 0 < oneCircleFullTubeCoefficient Real.pi
      (Real.sqrt (integerCausticRadiusSq Real.pi n)) := by
    unfold oneCircleFullTubeCoefficient oneCircleFullNormalCoefficient
    have hr : 0 < Real.sqrt (integerCausticRadiusSq Real.pi n) :=
      Real.sqrt_pos.2 hR
    positivity
  have hnorm := (physicalIntegerCircleTubeContribution_tendsto Real.pi_pos n hR).norm
  rw [Real.norm_eq_abs, abs_of_pos hcoeff] at hnorm
  have hupper := (tendsto_order.mp hnorm).2
    (2 * oneCircleFullTubeCoefficient Real.pi
      (Real.sqrt (integerCausticRadiusSq Real.pi n))) (by linarith)
  filter_upwards [hupper] with epsilon hepsilon
  exact le_of_lt hepsilon

/-- One simultaneous summable majorant controls every finite negative and
infinite nonnegative physical circle.  The finite-prefix quantifier is made
explicit here; it is the point at which the two geometric regimes are joined. -/
theorem eventually_fullCircleContribution_domination :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ branch,
      ‖fullCircleContribution epsilon branch‖ ≤ fullCircleMajorant branch := by
  have hnegative : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ n ∈ negativePhysicalPhaseFinset Real.pi Real.pi_pos,
        ‖physicalIntegerCircleTubeContribution Real.pi Real.pi_pos n epsilon‖ ≤
          2 * oneCircleFullTubeCoefficient Real.pi
            (Real.sqrt (integerCausticRadiusSq Real.pi n)) := by
    rw [eventually_all_finset]
    intro n hn
    exact eventually_negativeCircleContribution_le_majorant n hn
  have hpositive := eventually_positiveCircleContribution_domination
  filter_upwards [hnegative, hpositive] with epsilon hnegative hpositive branch
  cases branch with
  | inl z =>
      simpa [fullCircleContribution, fullCircleMajorant, fullCircleCoefficient] using
        hnegative z.1 z.2
  | inr n =>
      simpa [fullCircleContribution, fullCircleMajorant] using hpositive n

/-- The complete normal-profile coefficient is normalized by the same
physical limit as the actual posterior denominator.  This is obtained by
comparing two independently proved limits of the *same* full physical tube
series; it does not identify a coordinate proxy with a probability law. -/
theorem tsum_fullCircleCoefficient_eq_fullPhysicalIntegerPhaseTubeLimit :
    (∑' branch, fullCircleCoefficient branch) =
      fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos := by
  have hcoefficient : Tendsto (fun epsilon : ℝ =>
      ∑' branch, fullCircleContribution epsilon branch)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' branch, fullCircleCoefficient branch)) := by
    simpa [fullCircleData, leadingCoefficient, tanneryBranchLimit] using
      (tendsto_tsum_of_dominated_convergence fullCircleMajorant_summable
        fullCircleContribution_tendsto eventually_fullCircleContribution_domination)
  exact tendsto_nhds_unique hcoefficient
    tsum_fullCircleContribution_tendsto_existingLimit

/-- The fully assembled physical-circle tube posterior is eventually a
probability mass.  Both its normalization and its sign are derived from the
same physical branch contributions and majorant. -/
theorem eventually_fullCirclePosterior_isProbability :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∀ branch, 0 ≤ posteriorWeight fullCircleContribution epsilon branch) ∧
      (∑' branch, posteriorWeight fullCircleContribution epsilon branch) = 1 := by
  have htotal : Tendsto (fun epsilon : ℝ => ∑' branch,
      fullCircleContribution epsilon branch) (𝓝[>] (0 : ℝ))
      (𝓝 (leadingCoefficient fullCircleData)) := by
    simpa [fullCircleData, leadingCoefficient, tanneryBranchLimit] using
      (tendsto_tsum_of_dominated_convergence fullCircleMajorant_summable
        fullCircleContribution_tendsto eventually_fullCircleContribution_domination)
  have hleading : 0 < leadingCoefficient fullCircleData :=
    leadingCoefficient_pos fullCircleData
  have hden : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 < ∑' branch, fullCircleContribution epsilon branch :=
    (tendsto_order.mp htotal).1 _ (by linarith)
  filter_upwards [hden, self_mem_nhdsWithin] with epsilon hdenominator hepsilon
  constructor
  · intro branch
    unfold posteriorWeight
    exact div_nonneg (fullCircleContribution_nonneg hepsilon branch) hdenominator.le
  · rw [show (fun branch => posteriorWeight fullCircleContribution epsilon branch) =
      fun branch => fullCircleContribution epsilon branch /
        ∑' j, fullCircleContribution epsilon j by rfl]
    rw [tsum_div_const]
    exact div_self (ne_of_gt hdenominator)

/-- **Complete physical-tube branch law.**  The normalized law of every
strictly physical midpoint-caustic circle converges in total variation to the
Gaussian normal-profile mixture.  Together with the exact source-tube bridge,
this is a result about the full countable physical tube family, rather than a
positive-tail proxy.  It does not yet include the non-tube part of the planar
posterior. -/
theorem fullCirclePosterior_totalVariation_tendsto :
    Tendsto
      (fun epsilon : ℝ => branchTotalVariation
        (posteriorWeight fullCircleContribution epsilon)
        (selectedWeight fullCircleData))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply posteriorWeight_totalVariation_tendsto_zero_of_tannery
    fullCircleData fullCircleContribution fullCircleMajorant
  · exact fullCircleMajorant_summable
  · exact fullCircleContribution_tendsto
  · exact eventually_fullCircleContribution_domination

/-- Bounded observables of the complete physical circle label converge under
the same law.  This is the exact discrete bounded-Lipschitz consequence of
the physical tube theorem, not a claim about arbitrary ambient-plane tests. -/
theorem fullCirclePosterior_centeredObservable_tendsto_zero
    (observable : PhysicalCircleBranch → ℝ) (bound : ℝ)
    (observable_bound : ∀ branch, ‖observable branch‖ ≤ bound) :
    Tendsto
      (fun epsilon : ℝ => ∑' branch,
        (posteriorWeight fullCircleContribution epsilon branch -
          selectedWeight fullCircleData branch) * observable branch)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply boundedObservableDifference_tendsto_zero_of_dominated
    (posteriorWeight fullCircleContribution)
    (selectedWeight fullCircleData)
    (fun branch => (3 / leadingCoefficient fullCircleData) * fullCircleMajorant branch)
    observable bound observable_bound
  · exact fullCircleMajorant_summable.mul_left _
  · intro branch
    exact posteriorWeight_tendsto_selectedWeight_of_tannery
      fullCircleData fullCircleContribution fullCircleMajorant
      fullCircleMajorant_summable
      (by simpa [tanneryBranchLimit] using fullCircleContribution_tendsto)
      eventually_fullCircleContribution_domination branch
  · simpa using posteriorWeight_domination_of_tannery
      fullCircleData fullCircleContribution fullCircleMajorant
      fullCircleMajorant_summable
      (by simpa [tanneryBranchLimit] using fullCircleContribution_tendsto)
      eventually_fullCircleContribution_domination

end

end VPSP.P1FullRadialTubeLaw

#print axioms VPSP.P1FullRadialTubeLaw.fullCircleCoefficient_summable
#print axioms VPSP.P1FullRadialTubeLaw.tsum_fullCircleContribution_eq_physicalCausticSourceTubeSeries
#print axioms VPSP.P1FullRadialTubeLaw.fullCircleComplementContribution_tendsto_zero
#print axioms VPSP.P1FullRadialTubeLaw.fullCircleComplementTestContribution_tendsto_zero
#print axioms VPSP.P1FullRadialTubeLaw.eventually_fullCirclePosterior_isProbability
#print axioms VPSP.P1FullRadialTubeLaw.fullCirclePosterior_totalVariation_tendsto
#print axioms VPSP.P1FullRadialTubeLaw.fullCirclePosterior_centeredObservable_tendsto_zero
