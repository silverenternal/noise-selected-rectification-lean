import Research.NoiseSelectedRectification.RadialTwistBalancedPhaseGeometry
import Research.NoiseSelectedRectification.RadialTwistCausticLaw
import Research.NoiseSelectedRectification.PosteriorWeightedSeparationGate
import Research.NoiseSelectedRectification.RadialTwistPosteriorVelocityGrowth

/-!
# Actual Gaussian mass and first moment of balanced bad-phase tubes

The scalar tube estimates in `RadialTwistBalancedPhaseGeometry` are useful
bookkeeping, but the posterior is integrated against the actual planar source
law.  This file closes that gap.  A squared-radius tube is first embedded in
the exact closed radial tail, whose standard-Gaussian mass is known exactly.
The source first moment is then bounded on the tube itself.  No inverse map,
off-balance denominator, or fictitious one-dimensional source law is used.
-/

namespace VPSP.RadialTwistBalancedBadTubeMass

open Set MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistBalancedPhaseGeometry
open VPSP.PosteriorWeightedSeparationGate
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPosteriorVelocityGrowth

noncomputable section

/-- The actual planar source tube corresponding to an odd-`pi` caustic. -/
def positiveCausticSourceTube (kappa w : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {x | radiusSquared x ∈ positiveCausticTube kappa w n}

theorem measurableSet_positiveCausticSourceTube
    (kappa w : ℝ) (n : ℕ) :
    MeasurableSet (positiveCausticSourceTube kappa w n) := by
  unfold positiveCausticSourceTube positiveCausticTube
  exact measurableSet_Icc.preimage (by
    unfold radiusSquared
    fun_prop)

theorem positiveCausticSourceTube_subset_closedRadialTail
    (kappa w : ℝ) (n : ℕ) :
    positiveCausticSourceTube kappa w n ⊆
      closedRadialTail (positiveCausticRadiusSq kappa n - w) := by
  intro x hx
  exact hx.1

theorem pairwise_disjoint_positiveCausticSourceTube
    {kappa w : ℝ} (hkappa : 0 < kappa)
    (hwidth : 2 * w < 2 * Real.pi / kappa) :
    ∀ ⦃m n : ℕ⦄, m ≠ n →
      Disjoint (positiveCausticSourceTube kappa w m)
        (positiveCausticSourceTube kappa w n) := by
  intro m n hmn
  have hradial := pairwise_disjoint_positiveCausticTube hkappa hwidth hmn
  rw [Set.disjoint_left] at hradial ⊢
  intro x hxm hxn
  exact hradial hxm hxn

/-- The true planar Gaussian mass of one bad tube is controlled by the exact
radial tail at its inner boundary. -/
theorem standardGaussianMeasure_positiveCausticSourceTube_le
    {kappa w : ℝ} (hkappa : 0 < kappa) (_hw : 0 ≤ w)
    (hphysical : w ≤ 4) (n : ℕ) :
    standardGaussianMeasure (positiveCausticSourceTube kappa w n) ≤
      ENNReal.ofReal
        (Real.exp (-(positiveCausticRadiusSq kappa n - w) / 2)) := by
  have hlower : 0 ≤ positiveCausticRadiusSq kappa n - w := by
    have hR := positiveCausticRadiusSq_ge_four hkappa n
    linarith
  calc
    standardGaussianMeasure (positiveCausticSourceTube kappa w n) ≤
        standardGaussianMeasure
          (closedRadialTail (positiveCausticRadiusSq kappa n - w)) :=
      measure_mono (positiveCausticSourceTube_subset_closedRadialTail kappa w n)
    _ = ENNReal.ofReal
          (Real.exp (-(positiveCausticRadiusSq kappa n - w) / 2)) :=
      standardGaussianMeasure_closedRadialTail _ hlower

theorem norm_le_sqrt_causticTube_upper
    {kappa w : ℝ} {n : ℕ} {x : ℝ × ℝ}
    (hx : x ∈ positiveCausticSourceTube kappa w n) :
    ‖x‖ ≤ Real.sqrt (positiveCausticRadiusSq kappa n + w) := by
  have hR0 : 0 ≤ radiusSquared x := by
    unfold radiusSquared
    positivity
  have hupper : radiusSquared x ≤ positiveCausticRadiusSq kappa n + w := hx.2
  have hU0 : 0 ≤ positiveCausticRadiusSq kappa n + w := hR0.trans hupper
  have hsq := productNormSq_le_radiusSquared x
  have hsqrt := Real.sq_sqrt hU0
  have hnorm := norm_nonneg x
  have hsqrtnonneg := Real.sqrt_nonneg (positiveCausticRadiusSq kappa n + w)
  nlinarith

/-- Real form of the actual tube-mass bound. -/
theorem standardGaussianMeasure_positiveCausticSourceTube_toReal_le
    {kappa w : ℝ} (hkappa : 0 < kappa) (hw : 0 ≤ w)
    (hphysical : w ≤ 4) (n : ℕ) :
    (standardGaussianMeasure
        (positiveCausticSourceTube kappa w n)).toReal ≤
      Real.exp (-(positiveCausticRadiusSq kappa n - w) / 2) := by
  have hle := standardGaussianMeasure_positiveCausticSourceTube_le
    hkappa hw hphysical n
  have htop : ENNReal.ofReal
      (Real.exp (-(positiveCausticRadiusSq kappa n - w) / 2)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hreal :
      (standardGaussianMeasure
        (positiveCausticSourceTube kappa w n)).toReal ≤
        (ENNReal.ofReal
          (Real.exp (-(positiveCausticRadiusSq kappa n - w) / 2))).toReal :=
    ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  exact hreal

/-- Width-free mass envelope for the actual planar tube. -/
def actualBadTubeMassUpper (kappa w : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(positiveCausticRadiusSq kappa n - w) / 2)

/-- Width-free source-first-moment envelope for the actual planar tube. -/
def actualBadTubeFirstMomentUpper (kappa w : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (positiveCausticRadiusSq kappa n + w) *
    Real.exp (-(positiveCausticRadiusSq kappa n - w) / 2)

/-- The actual restricted planar first moment on one bad tube.  The estimate
is deliberately stated for the product norm used by the model; the bridge to
Euclidean radial energy is explicit above. -/
theorem setIntegral_norm_positiveCausticSourceTube_le
    {kappa w : ℝ} (hkappa : 0 < kappa) (hw : 0 ≤ w)
    (hphysical : w ≤ 4) (n : ℕ) :
    (∫ x in positiveCausticSourceTube kappa w n,
        ‖x‖ ∂standardGaussianMeasure) ≤
      Real.sqrt (positiveCausticRadiusSq kappa n + w) *
        Real.exp (-(positiveCausticRadiusSq kappa n - w) / 2) := by
  let U := Real.sqrt (positiveCausticRadiusSq kappa n + w)
  have hnormInt : IntegrableOn (fun x : ℝ × ℝ => ‖x‖)
      (positiveCausticSourceTube kappa w n) standardGaussianMeasure :=
    standardGaussianProductNormFirstMoment_integrable.integrableOn
  have hconstInt : IntegrableOn (fun _x : ℝ × ℝ => U)
      (positiveCausticSourceTube kappa w n) standardGaussianMeasure :=
    integrableOn_const
  have hmono :
      (∫ x in positiveCausticSourceTube kappa w n,
          ‖x‖ ∂standardGaussianMeasure) ≤
        ∫ _x in positiveCausticSourceTube kappa w n,
          U ∂standardGaussianMeasure := by
    exact setIntegral_mono_on hnormInt hconstInt
      (measurableSet_positiveCausticSourceTube kappa w n)
      (fun x hx => by
        dsimp [U]
        exact norm_le_sqrt_causticTube_upper hx)
  have hmass := standardGaussianMeasure_positiveCausticSourceTube_toReal_le
    hkappa hw hphysical n
  calc
    (∫ x in positiveCausticSourceTube kappa w n,
        ‖x‖ ∂standardGaussianMeasure) ≤
        ∫ _x in positiveCausticSourceTube kappa w n,
          U ∂standardGaussianMeasure := hmono
    _ = U *
        (standardGaussianMeasure
          (positiveCausticSourceTube kappa w n)).toReal := by
      rw [MeasureTheory.setIntegral_const]
      simp [smul_eq_mul, Measure.real, mul_comm]
    _ ≤ U * Real.exp
        (-(positiveCausticRadiusSq kappa n - w) / 2) := by
      exact mul_le_mul_of_nonneg_left hmass (by dsimp [U]; positivity)
    _ = Real.sqrt (positiveCausticRadiusSq kappa n + w) *
        Real.exp (-(positiveCausticRadiusSq kappa n - w) / 2) := by
      rfl

/-- One actual bad tube's contribution to the unnormalized posterior source
first moment.  This is the direct numerator term, not merely source mass. -/
theorem setIntegral_weighted_norm_positiveCausticSourceTube_le
    {kappa c t w : ℝ} (hc : 0 < c) (ht : t < 1)
    (hkappa : 0 < kappa) (hw : 0 ≤ w) (hphysical : w ≤ 4)
    (z : ℝ × ℝ) (n : ℕ) :
    (∫ x in positiveCausticSourceTube kappa w n,
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z
          ∂standardGaussianMeasure) ≤
      (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
        actualBadTubeFirstMomentUpper kappa w n := by
  let v := ouPosteriorVariance c t
  let P := (2 * Real.pi * v)⁻¹
  let tube := positiveCausticSourceTube kappa w n
  have hv : 0 < v := ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P, v]
    positivity
  have hweighted : IntegrableOn (fun x : ℝ × ℝ =>
      ‖x‖ * additiveGaussianKernelReal v
        (ouContractedInterpolation kappa c t x) z)
      tube standardGaussianMeasure := by
    simpa [v, tube] using
      (posteriorSourceFirstMoment_integrable
        (κ := kappa) hc ht z).integrableOn
  have hmajor : IntegrableOn (fun x : ℝ × ℝ => P * ‖x‖)
      tube standardGaussianMeasure :=
    (standardGaussianProductNormFirstMoment_integrable.const_mul P).integrableOn
  have hmono :
      (∫ x in tube,
          ‖x‖ * additiveGaussianKernelReal v
            (ouContractedInterpolation kappa c t x) z
            ∂standardGaussianMeasure) ≤
        ∫ x in tube, P * ‖x‖ ∂standardGaussianMeasure := by
    exact setIntegral_mono_on hweighted hmajor
      (measurableSet_positiveCausticSourceTube kappa w n)
      (fun x _hx => by
        have hkernel := additiveGaussianKernelReal_le_prefactor hv
          (ouContractedInterpolation kappa c t x) z
        simpa [P, mul_comm] using
          (mul_le_mul_of_nonneg_left hkernel (norm_nonneg x)))
  have hmoment := setIntegral_norm_positiveCausticSourceTube_le
    hkappa hw hphysical n
  calc
    (∫ x in positiveCausticSourceTube kappa w n,
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z
          ∂standardGaussianMeasure) ≤
        ∫ x in tube, P * ‖x‖ ∂standardGaussianMeasure := by
      simpa [v, tube] using hmono
    _ = P *
        (∫ x in positiveCausticSourceTube kappa w n,
          ‖x‖ ∂standardGaussianMeasure) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ P * actualBadTubeFirstMomentUpper kappa w n := by
      apply mul_le_mul_of_nonneg_left _ hP
      simpa [actualBadTubeFirstMomentUpper] using hmoment
    _ = (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
        actualBadTubeFirstMomentUpper kappa w n := by rfl

theorem summable_actualBadTubeMassUpper
    {kappa w : ℝ} (hkappa : 0 < kappa) :
    Summable (actualBadTubeMassUpper kappa w) := by
  have hbase := summable_exp_neg_positiveCausticRadiusSq_half hkappa
  have hscaled := hbase.mul_left (Real.exp (w / 2))
  refine hscaled.congr ?_
  intro n
  unfold actualBadTubeMassUpper
  rw [show Real.exp (-(positiveCausticRadiusSq kappa n - w) / 2) =
      Real.exp (w / 2) *
        Real.exp (-(positiveCausticRadiusSq kappa n) / 2) by
    rw [← Real.exp_add]
    congr 1
    ring]

theorem summable_actualBadTubeFirstMomentUpper
    {kappa w : ℝ} (hkappa : 0 < kappa) (hw : 0 ≤ w) :
    Summable (actualBadTubeFirstMomentUpper kappa w) := by
  have hfirst := summable_sqrt_positiveCausticRadiusSq_mul_exp_half hkappa
  have hmass := summable_exp_neg_positiveCausticRadiusSq_half hkappa
  have hsum : Summable (fun n : ℕ =>
      (Real.sqrt (positiveCausticRadiusSq kappa n) + Real.sqrt w) *
        Real.exp (-(positiveCausticRadiusSq kappa n) / 2)) := by
    convert hfirst.add (hmass.mul_left (Real.sqrt w)) using 1
    funext n
    ring
  have hscaled := hsum.mul_left (Real.exp (w / 2))
  apply hscaled.of_nonneg_of_le
  · intro n
    unfold actualBadTubeFirstMomentUpper
    positivity
  · intro n
    let R := positiveCausticRadiusSq kappa n
    have hR : 0 ≤ R := by
      dsimp [R]
      linarith [positiveCausticRadiusSq_ge_four hkappa n]
    have hsqrt : Real.sqrt (R + w) ≤ Real.sqrt R + Real.sqrt w := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have hR' := Real.sq_sqrt hR
        have hw' := Real.sq_sqrt hw
        nlinarith [mul_nonneg (Real.sqrt_nonneg R) (Real.sqrt_nonneg w)]
    have hexp : Real.exp (-(R - w) / 2) =
        Real.exp (w / 2) * Real.exp (-R / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [actualBadTubeFirstMomentUpper, R]
    rw [hexp]
    calc
      Real.sqrt (R + w) *
          (Real.exp (w / 2) * Real.exp (-R / 2)) =
          Real.exp (w / 2) *
            (Real.sqrt (R + w) * Real.exp (-R / 2)) := by ring
      _ ≤ Real.exp (w / 2) *
          ((Real.sqrt R + Real.sqrt w) * Real.exp (-R / 2)) := by
        gcongr

theorem tendsto_tsum_actualBadTubeMassUpper_natAdd
    (kappa w : ℝ) :
    Tendsto (fun N : ℕ =>
      ∑' n : ℕ, actualBadTubeMassUpper kappa w (n + N))
      atTop (𝓝 0) :=
  tendsto_sum_nat_add _

theorem tendsto_tsum_actualBadTubeFirstMomentUpper_natAdd
    (kappa w : ℝ) :
    Tendsto (fun N : ℕ =>
      ∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w (n + N))
      atTop (𝓝 0) :=
  tendsto_sum_nat_add _

/-- The actual zeroth moment of the union is finite and bounded by the
summed Gaussian tube envelope.  Disjointness is available above, but the
upper bound itself only needs countable subadditivity. -/
theorem standardGaussianMeasure_iUnion_positiveCausticSourceTube_le
    {kappa w : ℝ} (hkappa : 0 < kappa) (hw : 0 ≤ w)
    (hphysical : w ≤ 4) :
    standardGaussianMeasure
        (⋃ n : ℕ, positiveCausticSourceTube kappa w n) ≤
      ENNReal.ofReal (∑' n : ℕ, actualBadTubeMassUpper kappa w n) := by
  have hsum := summable_actualBadTubeMassUpper (w := w) hkappa
  calc
    standardGaussianMeasure
        (⋃ n : ℕ, positiveCausticSourceTube kappa w n) ≤
        ∑' n : ℕ,
          standardGaussianMeasure (positiveCausticSourceTube kappa w n) :=
      measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (actualBadTubeMassUpper kappa w n) := by
      exact ENNReal.tsum_le_tsum fun n => by
        simpa [actualBadTubeMassUpper] using
          standardGaussianMeasure_positiveCausticSourceTube_le
            hkappa hw hphysical n
    _ = ENNReal.ofReal
        (∑' n : ℕ, actualBadTubeMassUpper kappa w n) := by
      rw [ENNReal.ofReal_tsum_of_nonneg]
      · intro n
        unfold actualBadTubeMassUpper
        positivity
      · exact hsum

/-- The complete disjoint family of positive bad tubes contributes a finite,
explicit amount to the genuine posterior source numerator. -/
theorem setIntegral_weighted_norm_iUnion_positiveCausticSourceTube_le
    {kappa c t w : ℝ} (hc : 0 < c) (ht : t < 1)
    (hkappa : 0 < kappa) (hw : 0 ≤ w) (hphysical : w ≤ 4)
    (hwidth : 2 * w < 2 * Real.pi / kappa) (z : ℝ × ℝ) :
    (∫ x in ⋃ n : ℕ, positiveCausticSourceTube kappa w n,
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z
          ∂standardGaussianMeasure) ≤
      (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
        ∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w n := by
  let f : (ℝ × ℝ) → ℝ := fun x =>
    ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation kappa c t x) z
  let P := (2 * Real.pi * ouPosteriorVariance c t)⁻¹
  let tubes : ℕ → Set (ℝ × ℝ) :=
    fun n => positiveCausticSourceTube kappa w n
  have hfi : IntegrableOn f (⋃ n : ℕ, tubes n) standardGaussianMeasure := by
    dsimp [f, tubes]
    exact (posteriorSourceFirstMoment_integrable
      (κ := kappa) hc ht z).integrableOn
  have hdisj : Pairwise (fun m n => Disjoint (tubes m) (tubes n)) := by
    intro m n hmn
    dsimp [tubes]
    exact pairwise_disjoint_positiveCausticSourceTube hkappa hwidth hmn
  have hhas := hasSum_integral_iUnion
    (μ := standardGaussianMeasure) (f := f)
    (fun n => measurableSet_positiveCausticSourceTube kappa w n)
    hdisj hfi
  have hleft : Summable (fun n : ℕ =>
      ∫ x in tubes n, f x ∂standardGaussianMeasure) := hhas.summable
  have hright : Summable (fun n : ℕ =>
      P * actualBadTubeFirstMomentUpper kappa w n) :=
    (summable_actualBadTubeFirstMomentUpper hkappa hw).mul_left P
  have hterm : ∀ n : ℕ,
      (∫ x in tubes n, f x ∂standardGaussianMeasure) ≤
        P * actualBadTubeFirstMomentUpper kappa w n := by
    intro n
    dsimp [f, P, tubes]
    exact setIntegral_weighted_norm_positiveCausticSourceTube_le
      hc ht hkappa hw hphysical z n
  calc
    (∫ x in ⋃ n : ℕ, positiveCausticSourceTube kappa w n,
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z
          ∂standardGaussianMeasure) =
        ∑' n : ℕ, ∫ x in tubes n, f x ∂standardGaussianMeasure := by
      simpa [f, tubes] using hhas.tsum_eq.symm
    _ ≤ ∑' n : ℕ, P * actualBadTubeFirstMomentUpper kappa w n :=
      hleft.tsum_le_tsum hterm hright
    _ = P * ∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w n := by
      rw [← tsum_mul_left]
    _ = (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
        ∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w n := by rfl

end

end VPSP.RadialTwistBalancedBadTubeMass

#print axioms VPSP.RadialTwistBalancedBadTubeMass.standardGaussianMeasure_positiveCausticSourceTube_le
#print axioms VPSP.RadialTwistBalancedBadTubeMass.setIntegral_norm_positiveCausticSourceTube_le
#print axioms VPSP.RadialTwistBalancedBadTubeMass.setIntegral_weighted_norm_positiveCausticSourceTube_le
#print axioms VPSP.RadialTwistBalancedBadTubeMass.setIntegral_weighted_norm_iUnion_positiveCausticSourceTube_le
#print axioms VPSP.RadialTwistBalancedBadTubeMass.summable_actualBadTubeMassUpper
#print axioms VPSP.RadialTwistBalancedBadTubeMass.summable_actualBadTubeFirstMomentUpper
#print axioms VPSP.RadialTwistBalancedBadTubeMass.tendsto_tsum_actualBadTubeFirstMomentUpper_natAdd
#print axioms VPSP.RadialTwistBalancedBadTubeMass.standardGaussianMeasure_iUnion_positiveCausticSourceTube_le
