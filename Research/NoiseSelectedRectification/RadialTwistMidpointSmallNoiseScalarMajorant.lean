import Research.NoiseSelectedRectification.RadialTwistMidpointEnergyComplementGap
import Research.NoiseSelectedRectification.RadialTwistMidpointTargetEnergyBandTransport

/-!
# Full small-noise scalar majorant on a literal remote midpoint phase cell

The target-energy band and its complement are controlled by different valid
mechanisms: Jacobian transport plus planar Gaussian normalization on the band,
and a fixed target gap plus exponential height cancellation on the complement.
This file combines those disjoint source-side estimates, then scales the
already-proved response estimate by the same envelope.  It therefore closes a
common scalar/vector majorant for the literal midpoint phase series.  It does
not claim a full spatial-field limit or an advected-path limit.
-/

namespace VPSP.RadialTwistMidpointSmallNoiseScalarMajorant

open Filter Set Topology MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistMidpointInfiniteRadialFibers
open VPSP.RadialTwistMidpointRegularPhasePartition
open VPSP.RadialTwistMidpointRegularLocalFamily
open VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood
open VPSP.RadialTwistMidpointEnergyComplementGap
open VPSP.RadialTwistMidpointTargetEnergyBandTransport

noncomputable section

/-- A refresh-independent summable scalar envelope for the genuine small
phase regime.  The numerical `129` is `1+128`: target band plus complement.
It is explicit rather than optimized. -/
def midpointRemoteSmallNoiseScalarMajorant (i : ℕ × Bool) : ℝ :=
  (129 * Real.exp 3) * midpointRemoteBranchWeightMajorant i

theorem midpointPhaseCellTargetEnergyBand_subset_remotePhaseCell
    (i : ℕ × Bool) :
    midpointPhaseCellTargetEnergyBand i ⊆ midpointRemotePhaseCell i := by
  intro z hz
  exact hz.1

private theorem midpointPhaseCellTargetEnergyBand_union_complement
    (i : ℕ × Bool) :
    midpointPhaseCellTargetEnergyBand i ∪
        midpointPhaseCellTargetEnergyComplement i =
      midpointRemotePhaseCell i := by
  unfold midpointPhaseCellTargetEnergyComplement
  exact union_sdiff_cancel (midpointPhaseCellTargetEnergyBand_subset_remotePhaseCell i)

private theorem midpointPhaseCellTargetEnergyBand_disjoint_complement
    (i : ℕ × Bool) :
    Disjoint (midpointPhaseCellTargetEnergyBand i)
      (midpointPhaseCellTargetEnergyComplement i) := by
  unfold midpointPhaseCellTargetEnergyComplement
  exact (show Disjoint (midpointPhaseCellTargetEnergyBand i)
    (midpointRemotePhaseCell i \ midpointPhaseCellTargetEnergyBand i) from
      Set.disjoint_sdiff_right)

/-- The two verified small-phase estimates combine to a full literal-cell
scalar bound.  This is the first honest countable source-cell envelope in the
small regime; neither part uses the invalid uniform `c⁻¹` kernel height. -/
theorem midpointRemotePhaseCellSourceIntegral_le_smallNoiseScalarMajorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1)) :
    midpointRemotePhaseCellSourceIntegral c i ≤
      midpointRemoteSmallNoiseScalarMajorant i := by
  let S := midpointPhaseCellTargetEnergyBand i
  let C := midpointPhaseCellTargetEnergyComplement i
  let P := midpointRemotePhaseCell i
  have hactual := integrable_midpointActualSourceKernel hc
  have hsplit :
      ∫ z in S ∪ C, midpointActualSourceKernel c z ∂standardGaussianMeasure =
        ∫ z in S, midpointActualSourceKernel c z ∂standardGaussianMeasure +
          ∫ z in C, midpointActualSourceKernel c z ∂standardGaussianMeasure :=
    setIntegral_union
      (midpointPhaseCellTargetEnergyBand_disjoint_complement i)
      (measurableSet_midpointPhaseCellTargetEnergyComplement i)
      hactual.integrableOn hactual.integrableOn
  have hband :
      ∫ z in S, midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
        Real.exp 3 * midpointRemoteBranchWeightMajorant i := by
    simpa [S] using
      midpointActualSourceKernel_targetBand_le_smallNoise_weightMajorant hc i hsmall
  have hcomp :
      ∫ z in C, midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
        (128 * Real.exp 3) * midpointRemoteBranchWeightMajorant i := by
    simpa [C] using
      midpointPhaseCellTargetEnergyComplement_sourceIntegral_le_uniformMajorant hc i hsmall
  have hunion : S ∪ C = P := by
    simpa [S, C, P] using midpointPhaseCellTargetEnergyBand_union_complement i
  unfold midpointRemotePhaseCellSourceIntegral
  change ∫ z in P, midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
    midpointRemoteSmallNoiseScalarMajorant i
  calc
    ∫ z in P, midpointActualSourceKernel c z ∂standardGaussianMeasure =
        ∫ z in S ∪ C, midpointActualSourceKernel c z ∂standardGaussianMeasure := by
      rw [hunion]
    _ = ∫ z in S, midpointActualSourceKernel c z ∂standardGaussianMeasure +
          ∫ z in C, midpointActualSourceKernel c z ∂standardGaussianMeasure := hsplit
    _ ≤ (Real.exp 3 * midpointRemoteBranchWeightMajorant i) +
          ((128 * Real.exp 3) * midpointRemoteBranchWeightMajorant i) :=
      add_le_add hband hcomp
    _ = midpointRemoteSmallNoiseScalarMajorant i := by
      unfold midpointRemoteSmallNoiseScalarMajorant
      ring

theorem summable_midpointRemoteSmallNoiseScalarMajorant :
    Summable midpointRemoteSmallNoiseScalarMajorant := by
  unfold midpointRemoteSmallNoiseScalarMajorant
  exact summable_midpointRemoteBranchWeightMajorant.mul_left _

/-- One common summable vector envelope for both the newly closed small-noise
regime and the pre-existing moderate-noise regime.  It is deliberately a
constant multiple of the proven moderate vector envelope, so the Tannery
argument keeps a single phase-only majorant. -/
def midpointRemoteFullRegimeVectorMajorant (i : ℕ × Bool) : ℝ :=
  (129 * Real.exp 3) * midpointRemoteModerateVectorMajorant i

theorem summable_midpointRemoteFullRegimeVectorMajorant :
    Summable midpointRemoteFullRegimeVectorMajorant := by
  unfold midpointRemoteFullRegimeVectorMajorant
  exact summable_midpointRemoteModerateVectorMajorant.mul_left _

private theorem branchWeightMajorant_le_moderateVectorMajorant
    (i : ℕ × Bool) :
    midpointRemoteBranchWeightMajorant i ≤ midpointRemoteModerateVectorMajorant i := by
  have hweight : 0 ≤ midpointRemoteBranchWeightMajorant i := by
    unfold midpointRemoteBranchWeightMajorant
    positivity
  have hfactor : 1 ≤
      (26 + 8 * (i.1 : ℝ)) * (2 * ((i.1 : ℝ) + 1)) := by
    have hn : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
    nlinarith
  calc
    midpointRemoteBranchWeightMajorant i = 1 * midpointRemoteBranchWeightMajorant i := by ring
    _ ≤ ((26 + 8 * (i.1 : ℝ)) * (2 * ((i.1 : ℝ) + 1))) *
        midpointRemoteBranchWeightMajorant i :=
      mul_le_mul_of_nonneg_right hfactor hweight
    _ = midpointRemoteModerateVectorMajorant i := by
      unfold midpointRemoteModerateVectorMajorant midpointRemoteModerateScalarMajorant
      ring

private theorem response_weightMajorant_le_moderateVectorMajorant
    (i : ℕ × Bool) :
    (26 + 8 * (i.1 : ℝ)) * midpointRemoteBranchWeightMajorant i ≤
      midpointRemoteModerateVectorMajorant i := by
  have hweight : 0 ≤ midpointRemoteBranchWeightMajorant i := by
    unfold midpointRemoteBranchWeightMajorant
    positivity
  have hfactor : 1 ≤ 2 * ((i.1 : ℝ) + 1) := by
    have hn : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
    nlinarith
  calc
    (26 + 8 * (i.1 : ℝ)) * midpointRemoteBranchWeightMajorant i =
        1 * ((26 + 8 * (i.1 : ℝ)) * midpointRemoteBranchWeightMajorant i) := by ring
    _ ≤ (2 * ((i.1 : ℝ) + 1)) *
        ((26 + 8 * (i.1 : ℝ)) * midpointRemoteBranchWeightMajorant i) := by
      apply mul_le_mul_of_nonneg_right hfactor
      exact mul_nonneg (by positivity) hweight
    _ = midpointRemoteModerateVectorMajorant i := by
      unfold midpointRemoteModerateVectorMajorant midpointRemoteModerateScalarMajorant
      ring

private theorem scalar_smallNoise_norm_le_fullRegimeVectorMajorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1)) :
    ‖midpointRemotePhaseCellSourceIntegral c i‖ ≤
      midpointRemoteFullRegimeVectorMajorant i := by
  have hscalar := midpointRemotePhaseCellSourceIntegral_le_smallNoiseScalarMajorant
    hc i hsmall
  have hscalar0 : 0 ≤ midpointRemotePhaseCellSourceIntegral c i := by
    unfold midpointRemotePhaseCellSourceIntegral
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => by
      have hv : 0 < ouPosteriorVariance c (1 / 2 : ℝ) :=
        ouPosteriorVariance_pos hc (by norm_num)
      unfold midpointActualSourceKernel
      exact mul_nonneg (inv_pos.mpr (by positivity)).le (Real.exp_pos _).le)
  have hC : 0 ≤ 129 * Real.exp 3 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hscalar0]
  calc
    midpointRemotePhaseCellSourceIntegral c i ≤
        (129 * Real.exp 3) * midpointRemoteBranchWeightMajorant i := by
      simpa [midpointRemoteSmallNoiseScalarMajorant] using hscalar
    _ ≤ (129 * Real.exp 3) * midpointRemoteModerateVectorMajorant i :=
      mul_le_mul_of_nonneg_left
        (branchWeightMajorant_le_moderateVectorMajorant i) hC
    _ = midpointRemoteFullRegimeVectorMajorant i := rfl

private theorem vector_smallNoise_norm_le_fullRegimeVectorMajorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1)) :
    ‖midpointRemotePhaseCellSourceNumerator c i‖ ≤
      midpointRemoteFullRegimeVectorMajorant i := by
  have hresponse := norm_midpointRemotePhaseCellSourceNumerator_le_response_scalar hc i
  have hscalar := midpointRemotePhaseCellSourceIntegral_le_smallNoiseScalarMajorant
    hc i hsmall
  have hC : 0 ≤ 129 * Real.exp 3 := by positivity
  have hresponse0 : 0 ≤ 26 + 8 * (i.1 : ℝ) := by positivity
  calc
    ‖midpointRemotePhaseCellSourceNumerator c i‖ ≤
        (26 + 8 * (i.1 : ℝ)) * midpointRemotePhaseCellSourceIntegral c i := hresponse
    _ ≤ (26 + 8 * (i.1 : ℝ)) *
        ((129 * Real.exp 3) * midpointRemoteBranchWeightMajorant i) :=
      mul_le_mul_of_nonneg_left (by
        simpa [midpointRemoteSmallNoiseScalarMajorant] using hscalar) hresponse0
    _ = (129 * Real.exp 3) *
        ((26 + 8 * (i.1 : ℝ)) * midpointRemoteBranchWeightMajorant i) := by ring
    _ ≤ (129 * Real.exp 3) * midpointRemoteModerateVectorMajorant i :=
      mul_le_mul_of_nonneg_left
        (response_weightMajorant_le_moderateVectorMajorant i) hC
    _ = midpointRemoteFullRegimeVectorMajorant i := rfl

/-- The previously missing small-noise input to the countable Tannery step is
now supplied by the target-band/complement decomposition.  The result is an
actual two-regime convergence theorem for both scalar source mass and vector
source numerator, with a single proved summable phase-only envelope. -/
theorem midpointRemotePhaseCellScalarVector_tsum_tendsto_closed_smallNoise :
    Tendsto
        (fun c : ℝ =>
          ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceIntegral c i)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' i : ℕ × Bool, midpointRemoteBranchWeight i)) ∧
      Tendsto
        (fun c : ℝ =>
          ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceNumerator c i)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' i : ℕ × Bool, midpointRemoteBranchNumerator i)) := by
  apply midpointRemotePhaseCellScalarVector_tsum_tendsto
    midpointRemoteFullRegimeVectorMajorant
    summable_midpointRemoteFullRegimeVectorMajorant
    midpointRemotePhaseCellSourceIntegral_tendsto
    midpointRemotePhaseCellSourceNumerator_tendsto
  filter_upwards [self_mem_nhdsWithin] with c hc i
  by_cases hsmall : c < 1 / ((i.1 : ℝ) + 1)
  · exact ⟨scalar_smallNoise_norm_le_fullRegimeVectorMajorant hc i hsmall,
      vector_smallNoise_norm_le_fullRegimeVectorMajorant hc i hsmall⟩
  · have hmoderate : 1 / ((i.1 : ℝ) + 1) ≤ c := le_of_not_gt hsmall
    have hscalar := midpointRemotePhaseCellSourceIntegral_le_moderateMajorant
      hc i hmoderate
    have hscalar0 : 0 ≤ midpointRemotePhaseCellSourceIntegral c i := by
      unfold midpointRemotePhaseCellSourceIntegral
      exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => by
        have hv : 0 < ouPosteriorVariance c (1 / 2 : ℝ) :=
          ouPosteriorVariance_pos hc (by norm_num)
        unfold midpointActualSourceKernel
        exact mul_nonneg (inv_pos.mpr (by positivity)).le (Real.exp_pos _).le)
    have hC1 : 1 ≤ 129 * Real.exp 3 := by
      have hExp : 4 ≤ Real.exp 3 := by
        nlinarith [Real.add_one_le_exp 3]
      nlinarith
    have hvector := norm_midpointRemotePhaseCellSourceNumerator_le_moderateMajorant
      hc i hmoderate
    constructor
    · rw [Real.norm_eq_abs, abs_of_nonneg hscalar0]
      calc
        midpointRemotePhaseCellSourceIntegral c i ≤
            midpointRemoteModerateScalarMajorant i := hscalar
        _ ≤ midpointRemoteModerateVectorMajorant i :=
          midpointRemoteModerateScalarMajorant_le_vectorMajorant i
        _ ≤ (129 * Real.exp 3) * midpointRemoteModerateVectorMajorant i := by
          have hnonneg : 0 ≤ midpointRemoteModerateVectorMajorant i := by
            unfold midpointRemoteModerateVectorMajorant midpointRemoteModerateScalarMajorant
              midpointRemoteBranchWeightMajorant
            positivity
          nlinarith
        _ = midpointRemoteFullRegimeVectorMajorant i := rfl
    · calc
        ‖midpointRemotePhaseCellSourceNumerator c i‖ ≤
            midpointRemoteModerateVectorMajorant i := hvector
        _ ≤ (129 * Real.exp 3) * midpointRemoteModerateVectorMajorant i := by
          have hnonneg : 0 ≤ midpointRemoteModerateVectorMajorant i := by
            unfold midpointRemoteModerateVectorMajorant midpointRemoteModerateScalarMajorant
              midpointRemoteBranchWeightMajorant
            positivity
          nlinarith
        _ = midpointRemoteFullRegimeVectorMajorant i := rfl

end

end VPSP.RadialTwistMidpointSmallNoiseScalarMajorant

#print axioms
  VPSP.RadialTwistMidpointSmallNoiseScalarMajorant.midpointRemotePhaseCellSourceIntegral_le_smallNoiseScalarMajorant
#print axioms
  VPSP.RadialTwistMidpointSmallNoiseScalarMajorant.summable_midpointRemoteSmallNoiseScalarMajorant
#print axioms
  VPSP.RadialTwistMidpointSmallNoiseScalarMajorant.midpointRemotePhaseCellScalarVector_tsum_tendsto_closed_smallNoise
