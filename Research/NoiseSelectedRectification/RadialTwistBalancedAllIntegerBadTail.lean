import Research.NoiseSelectedRectification.RadialTwistBalancedFinalQuotient
import Research.NoiseSelectedRectification.RadialTwistBalancedRemoteTubeCutoff
import Research.NoiseSelectedRectification.RadialTwistCausticTubeDisjointness

/-!
# Closing the complete all-integer bad-tube tail

The global phase covering naturally produces tubes indexed by `ℤ`, whereas
the Gaussian tail estimate is indexed by the positive `ℕ` tail.  This file
bridges them without discarding negative phases.  A target-adaptive bounded
core contains every phase below the selected remote index, including the
finite physical negative prefix; only the shifted positive tail remains in
the actual outer numerator.
-/

namespace VPSP.RadialTwistBalancedAllIntegerBadTail

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistCausticTubeDisjointness
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.RadialTwistBalancedBadTubeMass
open VPSP.RadialTwistBalancedRemoteTubeCutoff
open VPSP.RadialTwistBalancedPhaseGeometry
open VPSP.RadialTwistBalancedPhaseCovering
open VPSP.RadialTwistBalancedFinalQuotient
open VPSP.RadialTwistBalancedLocalDenominator
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

/-- Squared source radius large enough to absorb every phase strictly before
the target-adaptive remote index.  The extra `pi/kappa` is the exact ceil
overshoot budget, not an arbitrary padding. -/
def balancedBadCoreRadiusSq (kappa S rho w : ℝ) : ℝ :=
  4 + S ^ 2 * (1 + rho) ^ 2 + Real.pi / kappa + w

def balancedBadCoreRadius (kappa S rho w : ℝ) : ℝ :=
  Real.sqrt (balancedBadCoreRadiusSq kappa S rho w)

theorem balancedBadCoreRadiusSq_pos
    {kappa S rho w : ℝ} (hkappa : 0 < kappa) (hw : 0 ≤ w) :
    0 < balancedBadCoreRadiusSq kappa S rho w := by
  unfold balancedBadCoreRadiusSq
  positivity

theorem balancedBadCoreRadius_nonneg (kappa S rho w : ℝ) :
    0 ≤ balancedBadCoreRadius kappa S rho w := Real.sqrt_nonneg _

theorem scale_le_balancedBadCoreRadius
    {kappa S rho w : ℝ} (hkappa : 0 < kappa) (hS : 0 ≤ S)
    (hrho : 0 ≤ rho) (hw : 0 ≤ w) :
    S * (1 + rho) ≤ balancedBadCoreRadius kappa S rho w := by
  have hleft : 0 ≤ S * (1 + rho) := by positivity
  have hcore : 0 ≤ balancedBadCoreRadius kappa S rho w :=
    balancedBadCoreRadius_nonneg _ _ _ _
  apply (sq_le_sq₀ hleft hcore).mp
  rw [show (balancedBadCoreRadius kappa S rho w) ^ 2 =
      balancedBadCoreRadiusSq kappa S rho w by
    unfold balancedBadCoreRadius
    exact Real.sq_sqrt (balancedBadCoreRadiusSq_pos hkappa hw).le]
  unfold balancedBadCoreRadiusSq
  have hpi : 0 ≤ Real.pi / kappa := by positivity
  nlinarith [sq_nonneg (S * (1 + rho))]

theorem integerCausticSourceTube_ofNat
    (kappa w : ℝ) (n : ℕ) :
    integerCausticSourceTube kappa w (n : ℤ) =
      positiveCausticSourceTube kappa w n := by
  ext x
  simp only [integerCausticSourceTube, positiveCausticSourceTube,
    Set.mem_setOf_eq]
  unfold integerCausticRadiusTube positiveCausticTube
  rw [integerCausticRadiusSq_ofNat]

/-- The selected index is positive on the nondegenerate target scale. -/
theorem balancedRemoteCausticIndex_pos
    {kappa S rho : ℝ} (hkappa : 0 < kappa) (hS : 0 < S)
    (hrho : 0 ≤ rho) :
    0 < balancedRemoteCausticIndex kappa S rho := by
  unfold balancedRemoteCausticIndex
  rw [Nat.ceil_pos]
  positivity

/-- Every earlier integer tube, including negative phases, lies below the
explicit core squared radius. -/
theorem earlier_integerCausticTube_upper_lt_coreSq
    {kappa S rho w : ℝ} (hkappa : 0 < kappa) (hS : 0 < S)
    (hrho : 0 ≤ rho) {n : ℤ}
    (hn : n < (balancedRemoteCausticIndex kappa S rho : ℤ)) :
    integerCausticRadiusSq kappa n + w <
      balancedBadCoreRadiusSq kappa S rho w := by
  let N := balancedRemoteCausticIndex kappa S rho
  have hNpos : 0 < N := balancedRemoteCausticIndex_pos hkappa hS hrho
  have hNint : n < (N : ℤ) := by simpa [N] using hn
  have hgap := integerCausticRadiusSq_gap hkappa hNint
  have hNat : integerCausticRadiusSq kappa (N : ℤ) =
      positiveCausticRadiusSq kappa N := integerCausticRadiusSq_ofNat kappa N
  have hupper := balancedRemoteCausticIndex_upper
    (kappa := kappa) (S := S) (rho := rho) hkappa
  rw [hNat] at hgap
  have hfirst : integerCausticRadiusSq kappa n + w ≤
      positiveCausticRadiusSq kappa N - 2 * Real.pi / kappa + w := by
    linarith
  calc
    integerCausticRadiusSq kappa n + w ≤
        positiveCausticRadiusSq kappa N - 2 * Real.pi / kappa + w := hfirst
    _ < (4 + S ^ 2 * (1 + rho) ^ 2 + 3 * Real.pi / kappa) -
          2 * Real.pi / kappa + w := by linarith
    _ = balancedBadCoreRadiusSq kappa S rho w := by
      unfold balancedBadCoreRadiusSq
      ring

/-- Actual exhaustive outer bad set is contained in the shifted positive
tail.  This is where the finite physical negative prefix is handled: it is
proved to lie in the core, not silently removed from the index set. -/
theorem allIntegerCausticOuterSourceTubes_subset_remotePositive
    {kappa S rho w : ℝ} (hkappa : 0 < kappa) (hS : 0 < S)
    (hrho : 0 ≤ rho) (hw : 0 ≤ w) :
    allIntegerCausticOuterSourceTubes kappa w
        (balancedBadCoreRadius kappa S rho w) ⊆
      ⋃ m : ℕ, positiveCausticSourceTube kappa w
        (m + balancedRemoteCausticIndex kappa S rho) := by
  intro x hx
  rcases Set.mem_iUnion.mp hx.1 with ⟨n, hnTube⟩
  let N := balancedRemoteCausticIndex kappa S rho
  have hcoreSq : 0 ≤ balancedBadCoreRadiusSq kappa S rho w :=
    (balancedBadCoreRadiusSq_pos hkappa hw).le
  have houterSq : balancedBadCoreRadiusSq kappa S rho w < ‖x‖ ^ 2 := by
    have hsqrt := hx.2
    change Real.sqrt (balancedBadCoreRadiusSq kappa S rho w) < ‖x‖ at hsqrt
    have hsq := Real.sq_sqrt hcoreSq
    have hsqLt := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).2 hsqrt
    rwa [hsq] at hsqLt
  have hradialOuter : balancedBadCoreRadiusSq kappa S rho w <
      radiusSquared x := houterSq.trans_le (productNormSq_le_radiusSquared x)
  have hnN : (N : ℤ) ≤ n := by
    by_contra hnot
    have hlt : n < (N : ℤ) := lt_of_not_ge hnot
    have hearly := earlier_integerCausticTube_upper_lt_coreSq
      hkappa hS hrho hlt (w := w)
    have htubeUpper : radiusSquared x ≤ integerCausticRadiusSq kappa n + w :=
      hnTube.2
    linarith
  let m : ℕ := (n - (N : ℤ)).toNat
  have hdiff : (0 : ℤ) ≤ n - (N : ℤ) := by omega
  have hmcast : (m : ℤ) = n - (N : ℤ) := by
    dsimp [m]
    rw [Int.toNat_of_nonneg hdiff]
  have hnrepr : n = ((m + N : ℕ) : ℤ) := by
    push_cast
    omega
  apply Set.mem_iUnion.2
  refine ⟨m, ?_⟩
  rw [← integerCausticSourceTube_ofNat, ← hnrepr]
  exact hnTube

/-- Actual posterior source first moment on a shifted positive tube union. -/
theorem setIntegral_weighted_norm_iUnion_positiveCausticSourceTube_natAdd_le
    {kappa c t w : ℝ} (hc : 0 < c) (ht : t < 1)
    (hkappa : 0 < kappa) (hw : 0 ≤ w) (hphysical : w ≤ 4)
    (hwidth : 2 * w < 2 * Real.pi / kappa) (z : ℝ × ℝ) (N : ℕ) :
    (∫ x in ⋃ n : ℕ, positiveCausticSourceTube kappa w (n + N),
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z
          ∂standardGaussianMeasure) ≤
      (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
        ∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w (n + N) := by
  let f : (ℝ × ℝ) → ℝ := fun x =>
    ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation kappa c t x) z
  let P := (2 * Real.pi * ouPosteriorVariance c t)⁻¹
  let tubes : ℕ → Set (ℝ × ℝ) :=
    fun n => positiveCausticSourceTube kappa w (n + N)
  have hfi : IntegrableOn f (⋃ n : ℕ, tubes n) standardGaussianMeasure := by
    exact (posteriorSourceFirstMoment_integrable
      (κ := kappa) hc ht z).integrableOn
  have hdisj : Pairwise (fun m n => Disjoint (tubes m) (tubes n)) := by
    intro m n hmn
    exact pairwise_disjoint_positiveCausticSourceTube hkappa hwidth (by omega)
  have hhas := hasSum_integral_iUnion
    (μ := standardGaussianMeasure) (f := f)
    (fun n => measurableSet_positiveCausticSourceTube kappa w (n + N))
    hdisj hfi
  have hleft : Summable (fun n : ℕ =>
      ∫ x in tubes n, f x ∂standardGaussianMeasure) := hhas.summable
  have htail : Summable (fun n : ℕ =>
      actualBadTubeFirstMomentUpper kappa w (n + N)) :=
    (summable_nat_add_iff N).2
      (summable_actualBadTubeFirstMomentUpper hkappa hw)
  have hright : Summable (fun n : ℕ =>
      P * actualBadTubeFirstMomentUpper kappa w (n + N)) :=
    htail.mul_left P
  have hterm : ∀ n : ℕ,
      (∫ x in tubes n, f x ∂standardGaussianMeasure) ≤
        P * actualBadTubeFirstMomentUpper kappa w (n + N) := by
    intro n
    exact setIntegral_weighted_norm_positiveCausticSourceTube_le
      hc ht hkappa hw hphysical z (n + N)
  calc
    (∫ x in ⋃ n : ℕ, positiveCausticSourceTube kappa w (n + N),
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z
          ∂standardGaussianMeasure) =
        ∑' n : ℕ, ∫ x in tubes n, f x ∂standardGaussianMeasure := by
      simpa [f, tubes] using hhas.tsum_eq.symm
    _ ≤ ∑' n : ℕ, P * actualBadTubeFirstMomentUpper kappa w (n + N) :=
      hleft.tsum_le_tsum hterm hright
    _ = P * ∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w (n + N) := by
      rw [tsum_mul_left]
    _ = _ := by rfl

/-- The complete actual outer bad numerator is controlled by the shifted
positive Gaussian tail. -/
theorem balancedAllIntegerBadSourceFirstMoment_le_remoteTail
    {kappa c S rho w : ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hS : 0 < S) (hrho : 0 ≤ rho) (hw : 0 ≤ w) (hphysical : w ≤ 4)
    (hwidth : 2 * w < 2 * Real.pi / kappa) (z : ℝ × ℝ) :
    balancedAllIntegerBadSourceFirstMoment kappa c w
        (balancedBadCoreRadius kappa S rho w) z ≤
      (2 * Real.pi * ouPosteriorVariance c (contractedBalanceTime c))⁻¹ *
        ∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w
          (n + balancedRemoteCausticIndex kappa S rho) := by
  let tstar := contractedBalanceTime c
  let f : (ℝ × ℝ) → ℝ := fun x =>
    ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c tstar)
      (ouContractedInterpolation kappa c tstar x) z
  let remote := ⋃ n : ℕ, positiveCausticSourceTube kappa w
    (n + balancedRemoteCausticIndex kappa S rho)
  have ht : tstar < 1 := contractedBalanceTime_lt_one hc.le hc1
  have hmono :
      (∫ x in allIntegerCausticOuterSourceTubes kappa w
          (balancedBadCoreRadius kappa S rho w), f x
          ∂standardGaussianMeasure) ≤
        ∫ x in remote, f x ∂standardGaussianMeasure := by
    exact setIntegral_mono_set
      ((posteriorSourceFirstMoment_integrable (κ := kappa) hc ht z).integrableOn)
      (Filter.Eventually.of_forall fun x => mul_nonneg (norm_nonneg x)
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos hc ht) _ _))
      (Filter.Eventually.of_forall fun x hx =>
        allIntegerCausticOuterSourceTubes_subset_remotePositive
          hkappa hS hrho hw hx)
  have hremote :=
    setIntegral_weighted_norm_iUnion_positiveCausticSourceTube_natAdd_le
      hc ht hkappa hw hphysical hwidth z
        (balancedRemoteCausticIndex kappa S rho)
  unfold balancedAllIntegerBadSourceFirstMoment
  exact hmono.trans (by simpa [f, remote, tstar] using hremote)

/-- Factored version exposing the target-quadratic Gaussian exponent. -/
theorem balancedAllIntegerBadSourceFirstMoment_le_factored
    {kappa c S rho w : ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hS : 0 < S) (hrho : 0 ≤ rho) (hw : 0 ≤ w) (hphysical : w ≤ 4)
    (hwidth : 2 * w < 2 * Real.pi / kappa) (z : ℝ × ℝ) :
    balancedAllIntegerBadSourceFirstMoment kappa c w
        (balancedBadCoreRadius kappa S rho w) z ≤
      (2 * Real.pi * ouPosteriorVariance c (contractedBalanceTime c))⁻¹ *
        (Real.exp (-(positiveCausticRadiusSq kappa
          (balancedRemoteCausticIndex kappa S rho) - w) / 2) *
          ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
            (positiveCausticRadiusSq kappa
              (balancedRemoteCausticIndex kappa S rho)) w n) := by
  have htail := balancedAllIntegerBadSourceFirstMoment_le_remoteTail
    hkappa hc hc1 hS hrho hw hphysical hwidth z
  have hfactor := tsum_actualBadTubeFirstMomentUpper_natAdd_le_factored
    hkappa hw (balancedRemoteCausticIndex kappa S rho)
  have hP : 0 ≤
      (2 * Real.pi * ouPosteriorVariance c (contractedBalanceTime c))⁻¹ := by
    have ht := contractedBalanceTime_lt_one hc.le hc1
    have hv := ouPosteriorVariance_pos hc ht
    positivity
  exact htail.trans (mul_le_mul_of_nonneg_left hfactor hP)

/-- The first remote exponent already has the desired target-quadratic
strength.  This is the exact exponent comparison on the numerator side. -/
theorem remoteTubeLeadingExp_le_targetGaussian
    {kappa S rho w : ℝ} (hkappa : 0 < kappa) (hw : w ≤ 4) :
    Real.exp (-(positiveCausticRadiusSq kappa
        (balancedRemoteCausticIndex kappa S rho) - w) / 2) ≤
      Real.exp (-(S ^ 2 * (1 + rho) ^ 2) / 2) := by
  have hR := balancedRemoteCausticIndex_lower
    (kappa := kappa) (S := S) (rho := rho) hkappa
  rw [Real.exp_le_exp]
  have hpi : 0 < Real.pi / kappa := by positivity
  linarith

/-- Exact-balance posterior quotient with the all-integer bad integral fully
replaced by the shifted positive tail.  No negative phase is omitted: the
set-theoretic theorem above places all earlier phases inside the displayed
core radius. -/
theorem balancedPosteriorConditionalFirstMoment_le_remoteFactored
    {kappa c eta S w : ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (heta : 0 < eta) (hS : 0 < S) (hw0 : 0 ≤ w) (hw4 : w ≤ 4)
    (hwidthCover : kappa * w ≤ Real.pi)
    (hwidthDisjoint : 2 * w < 2 * Real.pi / kappa)
    (z : ℝ × ℝ)
    (htarget : 2 * ‖z‖ ≤
      Real.sqrt (2 * contractedIdentityCoefficient c (contractedBalanceTime c) *
        contractedBalanceTime c) * Real.sin (kappa * w / 2) *
          balancedBadCoreRadius kappa S ‖z‖ w) :
    posteriorConditionalFirstMoment kappa c (contractedBalanceTime c) z ≤
      balancedBadCoreRadius kappa S ‖z‖ w +
      (posteriorKernelReal c (contractedBalanceTime c)
          ((Real.sqrt (2 * contractedIdentityCoefficient c (contractedBalanceTime c) *
            contractedBalanceTime c) * Real.sin (kappa * w / 2) *
              balancedBadCoreRadius kappa S ‖z‖ w / 2) ^ 2) *
          standardGaussianProductNormFirstMoment +
        (2 * Real.pi * ouPosteriorVariance c (contractedBalanceTime c))⁻¹ *
          (Real.exp (-(positiveCausticRadiusSq kappa
            (balancedRemoteCausticIndex kappa S ‖z‖) - w) / 2) *
            ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
              (positiveCausticRadiusSq kappa
                (balancedRemoteCausticIndex kappa S ‖z‖)) w n)) /
      (balancedTargetDenominatorLower kappa c eta z).toReal := by
  let R := balancedBadCoreRadius kappa S ‖z‖ w
  let G := posteriorKernelReal c (contractedBalanceTime c)
      ((Real.sqrt (2 * contractedIdentityCoefficient c (contractedBalanceTime c) *
        contractedBalanceTime c) * Real.sin (kappa * w / 2) * R / 2) ^ 2) *
      standardGaussianProductNormFirstMoment
  let B := balancedAllIntegerBadSourceFirstMoment kappa c w R z
  let U := (2 * Real.pi * ouPosteriorVariance c (contractedBalanceTime c))⁻¹ *
      (Real.exp (-(positiveCausticRadiusSq kappa
        (balancedRemoteCausticIndex kappa S ‖z‖) - w) / 2) *
        ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
          (positiveCausticRadiusSq kappa
            (balancedRemoteCausticIndex kappa S ‖z‖)) w n)
  let L := (balancedTargetDenominatorLower kappa c eta z).toReal
  have hq := balancedPosteriorConditionalFirstMoment_le_finalQuotient
    hkappa hc hc1 heta hw0 hwidthCover
      (balancedBadCoreRadius_nonneg kappa S ‖z‖ w) z htarget
  have hB : B ≤ U := by
    dsimp [B, U, R]
    exact balancedAllIntegerBadSourceFirstMoment_le_factored
      hkappa hc hc1 hS (norm_nonneg z) hw0 hw4 hwidthDisjoint z
  have hL : 0 < L := by
    dsimp [L]
    exact balancedTargetDenominatorLower_toReal_pos hkappa hc hc1 heta z
  have hfrac : (G + B) / L ≤ (G + U) / L :=
    div_le_div_of_nonneg_right (add_le_add_right hB G) hL.le
  have hsum := add_le_add_right hfrac R
  simpa [R, G, B, U, L] using hq.trans hsum

end

end VPSP.RadialTwistBalancedAllIntegerBadTail

#print axioms VPSP.RadialTwistBalancedAllIntegerBadTail.allIntegerCausticOuterSourceTubes_subset_remotePositive
#print axioms VPSP.RadialTwistBalancedAllIntegerBadTail.balancedAllIntegerBadSourceFirstMoment_le_factored
