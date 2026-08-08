import Research.NoiseSelectedRectification.RadialTwistMidpointCausticTubePolarBridge
import Research.NoiseSelectedRectification.RadialTwistMidpointCausticTailSchedule

/-!
# Exact bounded/tail exhaustion of the midpoint caustic complement

The measurable tube decomposition deliberately leaves a source-space
complement.  This file separates that complement into a bounded part and a
tail at the scale-matched cutoff `R(epsilon) = -4 log epsilon`.  The split is
exact, while the tail is proved to be `O(epsilon)` at the true
codimension-one normalization.

The bounded complement is retained explicitly.  In particular, these
results do not erase the origin, tube boundaries, or bounded noncaustic
annuli by an a.e. slogan; those regions require their own exhaustion theorem.
-/

namespace VPSP.RadialTwistMidpointCausticComplementExhaustion

open Filter Topology Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistMidpointCausticTubePolarBridge
open VPSP.RadialTwistMidpointCausticTailSchedule

noncomputable section

/-- The part of the source-tube complement strictly below a squared-radius
cutoff.  It is not asserted to be uniformly noncaustic. -/
def physicalCausticBoundedComplement
    (κ : ℝ) (hκ : 0 < κ) (R : ℝ) : Set (ℝ × ℝ) :=
  physicalCausticSourceTubeComplement κ hκ \ closedRadialTail R

/-- The part of the source-tube complement in the closed radial tail. -/
def physicalCausticTailComplement
    (κ : ℝ) (hκ : 0 < κ) (R : ℝ) : Set (ℝ × ℝ) :=
  physicalCausticSourceTubeComplement κ hκ ∩ closedRadialTail R

theorem measurableSet_physicalCausticBoundedComplement
    {κ R : ℝ} (hκ : 0 < κ) :
    MeasurableSet (physicalCausticBoundedComplement κ hκ R) :=
  (measurableSet_physicalCausticSourceTubeComplement hκ).diff
    (measurableSet_closedRadialTail R)

theorem measurableSet_physicalCausticTailComplement
    {κ R : ℝ} (hκ : 0 < κ) :
    MeasurableSet (physicalCausticTailComplement κ hκ R) :=
  (measurableSet_physicalCausticSourceTubeComplement hκ).inter
    (measurableSet_closedRadialTail R)

/-- Exact partition of the explicit source complement at any radial cutoff. -/
theorem physicalCausticBoundedComplement_union_tail
    {κ R : ℝ} (hκ : 0 < κ) :
    physicalCausticBoundedComplement κ hκ R ∪
        physicalCausticTailComplement κ hκ R =
      physicalCausticSourceTubeComplement κ hκ := by
  exact Set.sdiff_union_inter _ _

theorem disjoint_physicalCausticBoundedComplement_tail
    {κ R : ℝ} (hκ : 0 < κ) :
    Disjoint (physicalCausticBoundedComplement κ hκ R)
      (physicalCausticTailComplement κ hκ R) := by
  rw [Set.disjoint_left]
  intro x hxBound hxTail
  exact hxBound.2 hxTail.2

/-- Exact integral split of the explicit source complement. -/
theorem integral_sourceTubeComplement_eq_bounded_add_tail
    {κ ε R : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    (∫ x in physicalCausticSourceTubeComplement κ hκ,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) =
      (∫ x in physicalCausticBoundedComplement κ hκ R,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) +
      (∫ x in physicalCausticTailComplement κ hκ R,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) := by
  have hInt := integrable_midpointRescaledDenominatorIntegrand
    (κ := κ) hε
  have hsplit := MeasureTheory.setIntegral_union
    (disjoint_physicalCausticBoundedComplement_tail (R := R) hκ)
    (measurableSet_physicalCausticTailComplement (R := R) hκ)
    hInt.integrableOn hInt.integrableOn
  rw [physicalCausticBoundedComplement_union_tail (R := R) hκ] at hsplit
  exact hsplit

/-- Removing the tube union can only decrease the nonnegative tail
contribution. -/
theorem setIntegral_physicalCausticTailComplement_le_closedRadialTail
    {κ ε R : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    (∫ x in physicalCausticTailComplement κ hκ R,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) ≤
      ∫ x in closedRadialTail R,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure := by
  apply setIntegral_mono_set
    ((integrable_midpointRescaledDenominatorIntegrand
      (κ := κ) hε).integrableOn)
  · exact Filter.Eventually.of_forall fun x => by
      unfold midpointRescaledDenominatorIntegrand
      exact mul_nonneg hε.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hε) (by norm_num)) _ _)
  · exact Filter.Eventually.of_forall fun x hx => hx.2

/-- Scale-matched quantitative control of the tail part of the explicit
complement. -/
theorem setIntegral_physicalCausticTailComplement_schedule_le
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ x in physicalCausticTailComplement κ hκ
          (causticTailRadius ε),
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) ≤
      (2 / Real.pi) * ε := by
  exact (setIntegral_physicalCausticTailComplement_le_closedRadialTail
    hκ hε).trans
      (setIntegral_midpointRescaledDenominatorIntegrand_causticTail_le
        hε hε1)

/-- The tail part of the explicit complement vanishes under the logarithmic
cutoff schedule.  Only the bounded complement remains for the final caustic
exhaustion argument. -/
theorem physicalCausticTailComplement_schedule_tendsto_zero
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto
      (fun ε : ℝ =>
        ∫ x in physicalCausticTailComplement κ hκ
            (causticTailRadius ε),
          midpointRescaledDenominatorIntegrand κ ε x
          ∂standardGaussianMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ∫ x in physicalCausticTailComplement κ hκ
          (causticTailRadius ε),
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun x => by
      unfold midpointRescaledDenominatorIntegrand
      exact mul_nonneg hε.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hε) (by norm_num)) _ _)
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ x in physicalCausticTailComplement κ hκ
          (causticTailRadius ε),
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) ≤ (2 / Real.pi) * ε := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with ε hε
    exact setIntegral_physicalCausticTailComplement_schedule_le
      hκ hε.1 hε.2
  have hlim : Tendsto (fun ε : ℝ => (2 / Real.pi) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
  exact squeeze_zero' hnonneg hupper hlim

end

end VPSP.RadialTwistMidpointCausticComplementExhaustion

#print axioms VPSP.RadialTwistMidpointCausticComplementExhaustion.integral_sourceTubeComplement_eq_bounded_add_tail
#print axioms VPSP.RadialTwistMidpointCausticComplementExhaustion.setIntegral_physicalCausticTailComplement_schedule_le
#print axioms VPSP.RadialTwistMidpointCausticComplementExhaustion.physicalCausticTailComplement_schedule_tendsto_zero
