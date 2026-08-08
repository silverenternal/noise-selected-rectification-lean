import Research.NoiseSelectedRectification.RadialTwistMidpointCausticTubeDecomposition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Polar change-of-variables bridge for one actual caustic source tube

This file connects the source-space normalization `epsilon * K` with the
normal-coordinate normalization `epsilon^2 * K`.  The extra factor is the
Jacobian `dq = epsilon du`; keeping it explicit prevents confusing the
two-dimensional pointwise kernel cancellation with the caustic denominator
scale.
-/

namespace VPSP.RadialTwistMidpointCausticTubePolarBridge

open Filter Topology Real Set MeasureTheory intervalIntegral
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedSurjectivity
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistMidpointCausticTubeCoordinates
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.RadialTwistMidpointOneCircleAngularLift
open VPSP.RadialTwistMidpointCircleSeriesTannery
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistCausticRadiusSummability

noncomputable section

/-- Radial polar integrand of the actual `epsilon`-rescaled denominator. -/
def midpointRescaledDenominatorRadialIntegrand
    (κ ε q : ℝ) : ℝ :=
  q * ((2 * Real.pi)⁻¹ * Real.exp (-(q ^ 2) / 2)) *
    (ε * additiveGaussianKernelReal
      (ouPosteriorVariance (ε ^ 2) (1 / 2 : ℝ))
      (ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) (q, 0)) 0)

/-- Lebesgue-density form of the actual source integrand. -/
def midpointRescaledDenominatorLebesgueIntegrand
    (κ ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  (standardGaussianDensity x).toReal *
    midpointRescaledDenominatorIntegrand κ ε x

theorem sourceTubeContribution_eq_volume
    {κ ε : ℝ} (hκ : 0 < κ) (n : ℤ) :
    physicalIntegerCircleSourceTubeContribution κ hκ n ε =
      ∫ x in physicalIntegerCircleSourceTube κ hκ n,
        midpointRescaledDenominatorLebesgueIntegrand κ ε x ∂volume := by
  let S := physicalIntegerCircleSourceTube κ hκ n
  have hS : MeasurableSet S :=
    measurableSet_physicalIntegerCircleSourceTube hκ n
  have htop : ∀ᵐ x ∂(volume.restrict S),
      standardGaussianDensity x < ⊤ :=
    Filter.Eventually.of_forall fun x => by
      simp [standardGaussianDensity]
  unfold physicalIntegerCircleSourceTubeContribution standardGaussianMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    standardGaussianDensity_measurable htop _ hS]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  simp [midpointRescaledDenominatorLebesgueIntegrand, smul_eq_mul]

theorem midpointRescaledDenominatorLebesgueIntegrand_rotate
    (κ ε θ : ℝ) (x : ℝ × ℝ) :
    midpointRescaledDenominatorLebesgueIntegrand κ ε (rotate θ x) =
      midpointRescaledDenominatorLebesgueIntegrand κ ε x := by
  have hcentre := ouContractedInterpolation_rotate κ (ε ^ 2)
    (1 / 2 : ℝ) θ x
  have hkernel : additiveGaussianKernelReal
      (ouPosteriorVariance (ε ^ 2) (1 / 2 : ℝ))
      (ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) (rotate θ x)) 0 =
    additiveGaussianKernelReal
      (ouPosteriorVariance (ε ^ 2) (1 / 2 : ℝ))
      (ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x) 0 := by
    rw [hcentre]
    unfold additiveGaussianKernelReal
    congr 2
    have hzero : (0 : ℝ × ℝ) - rotate θ
        (ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x) =
      rotate θ ((0 : ℝ × ℝ) -
        ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x) := by
      ext <;> simp [rotate] <;> ring
    rw [hzero, radiusSquared_rotate]
  unfold midpointRescaledDenominatorLebesgueIntegrand
    midpointRescaledDenominatorIntegrand standardGaussianDensity
  rw [radiusSquared_rotate, hkernel]

theorem polar_midpointRescaledDenominatorLebesgueIntegrand_eq_radial
    {q : ℝ} (_hq : 0 < q) (κ ε θ : ℝ) :
    q * midpointRescaledDenominatorLebesgueIntegrand κ ε
        (polarCoord.symm (q, θ)) =
      midpointRescaledDenominatorRadialIntegrand κ ε q := by
  have hpolar : polarCoord.symm (q, θ) = rotate θ (q, 0) := by
    ext <;> simp [polarCoord_symm_apply, rotate] <;> ring
  rw [hpolar, midpointRescaledDenominatorLebesgueIntegrand_rotate]
  unfold midpointRescaledDenominatorLebesgueIntegrand
    midpointRescaledDenominatorRadialIntegrand
    midpointRescaledDenominatorIntegrand standardGaussianDensity
  rw [ENNReal.toReal_ofReal]
  · simp [radiusSquared]
    ring
  · positivity

/-- Exact polar integration on an annular source tube. -/
theorem integral_radialSourceTube_eq_two_pi_mul_radial
    {r δ : ℝ} (_hr : 0 < r) (hδ : 0 < δ) (hδHalf : δ ≤ r / 2)
    (κ ε : ℝ) :
    (∫ x in {x : ℝ × ℝ |
        |Real.sqrt (radiusSquared x) - r| < δ},
        midpointRescaledDenominatorLebesgueIntegrand κ ε x ∂volume) =
      (2 * Real.pi) *
        ∫ q in Ioo (r - δ) (r + δ),
          midpointRescaledDenominatorRadialIntegrand κ ε q ∂volume := by
  let S : Set (ℝ × ℝ) :=
    {x | |Real.sqrt (radiusSquared x) - r| < δ}
  have hS : MeasurableSet S := by
    have hrs : Measurable (fun x : ℝ × ℝ => radiusSquared x) := by
      unfold radiusSquared
      fun_prop
    exact measurableSet_lt ((hrs.sqrt.sub measurable_const).abs)
      measurable_const
  have htarget : MeasurableSet polarCoord.target :=
    polarCoord.open_target.measurableSet
  let P : Set (ℝ × ℝ) :=
    Ioo (r - δ) (r + δ) ×ˢ Ioo (-Real.pi) Real.pi
  have hP : MeasurableSet P := measurableSet_Ioo.prod measurableSet_Ioo
  have hrLower : 0 ≤ r - δ := by linarith
  rw [← MeasureTheory.integral_indicator hS]
  rw [← integral_comp_polarCoord_symm]
  calc
    (∫ p in polarCoord.target,
        p.1 • S.indicator
          (midpointRescaledDenominatorLebesgueIntegrand κ ε)
          (polarCoord.symm p) ∂volume) =
        ∫ p in P,
          midpointRescaledDenominatorRadialIntegrand κ ε p.1 * 1
          ∂volume := by
      rw [← MeasureTheory.integral_indicator htarget,
        ← MeasureTheory.integral_indicator hP]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ polarCoord.target
      · have hpq : 0 < p.1 := hp.1
        have hpθ : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
        have hrsPolar : radiusSquared (polarCoord.symm p) = p.1 ^ 2 := by
          unfold radiusSquared
          simp [polarCoord_symm_apply]
          nlinarith [Real.sin_sq_add_cos_sq p.2]
        have hsqrtPolar : Real.sqrt (radiusSquared (polarCoord.symm p)) = p.1 := by
          rw [hrsPolar, Real.sqrt_sq hpq.le]
        have hmem : polarCoord.symm p ∈ S ↔
            p.1 ∈ Ioo (r - δ) (r + δ) := by
          dsimp [S]
          rw [hsqrtPolar, abs_lt]
          constructor
          · rintro ⟨hl, hu⟩
            exact ⟨by linarith, by linarith⟩
          · rintro ⟨hl, hu⟩
            exact ⟨by linarith, by linarith⟩
        by_cases hq : p.1 ∈ Ioo (r - δ) (r + δ)
        · have hpP : p ∈ P := ⟨hq, hpθ⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpP,
            Set.indicator_of_mem (hmem.mpr hq)]
          rw [smul_eq_mul,
            polar_midpointRescaledDenominatorLebesgueIntegrand_eq_radial
              hpq κ ε p.2]
          ring
        · have hpP : p ∉ P := fun h => hq h.1
          have hpS : polarCoord.symm p ∉ S := fun h => hq (hmem.mp h)
          rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hpP,
            Set.indicator_of_notMem hpS]
          simp
      · have hpP : p ∉ P := by
          intro h
          apply hp
          exact ⟨lt_of_le_of_lt hrLower h.1.1, h.2⟩
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpP]
    _ = (2 * Real.pi) *
        ∫ q in Ioo (r - δ) (r + δ),
          midpointRescaledDenominatorRadialIntegrand κ ε q ∂volume := by
      dsimp [P]
      rw [Measure.volume_eq_prod]
      rw [MeasureTheory.setIntegral_prod_mul
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (midpointRescaledDenominatorRadialIntegrand κ ε)
        (fun _ : ℝ => (1 : ℝ))
        (Ioo (r - δ) (r + δ)) (Ioo (-Real.pi) Real.pi)]
      have hangle : ∫ _θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ) =
          2 * Real.pi := by
        rw [MeasureTheory.integral_const]
        simp [Real.pi_pos.le]
        ring
      rw [hangle]
      ring

/-- The one-circle normal integrand is exactly `epsilon` times the radial
source integrand evaluated at `q=r+epsilon*u`. -/
theorem rescaledOneCircleLikelihoodIntegrand_axis_eq
    {ε : ℝ} (_hε : 0 < ε) (κ r u : ℝ)
    (hpositive : 0 ≤ r + ε * u) :
    rescaledOneCircleLikelihoodIntegrand κ r ε (0, u) =
      ε * midpointRescaledDenominatorRadialIntegrand κ ε (r + ε * u) := by
  have hcoord : causticTubeCoordinate r (0, ε * u) = (r + ε * u, 0) := by
    ext <;> simp [causticTubeCoordinate]
  unfold rescaledOneCircleLikelihoodIntegrand
    midpointRescaledDenominatorRadialIntegrand actualMidpointTubeCentre
    sourceGaussianTubeFactor
  rw [hcoord, abs_of_nonneg hpositive]
  ring

/-- Affine radial substitution on one positive physical tube.  Endpoint
choices are immaterial for Lebesgue integration, but both conversions are
written explicitly rather than hidden behind an a.e. assertion. -/
theorem integral_radialTube_eq_rescaledNormal
    {κ r δ ε : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδHalf : δ ≤ r / 2)
    (hr : 0 < r) :
    (∫ q in Ioo (r - δ) (r + δ),
        midpointRescaledDenominatorRadialIntegrand κ ε q ∂volume) =
      ∫ u : ℝ, physicalTubeNormalIntegrand κ r δ 0 ε u ∂volume := by
  have hdivpos : 0 < δ / ε := div_pos hδ hε
  have hnegDiv : -δ / ε = -(δ / ε) := by ring
  have ha : -δ / ε ≤ δ / ε := by
    rw [hnegDiv]
    exact (neg_nonpos.mpr hdivpos.le).trans hdivpos.le
  have hrLower : 0 ≤ r - δ := by linarith
  have hnormal :
      (fun u : ℝ => physicalTubeNormalIntegrand κ r δ 0 ε u) =
        (Icc (-δ / ε) (δ / ε)).indicator
          (fun u => ε * midpointRescaledDenominatorRadialIntegrand κ ε
            (r + ε * u)) := by
    funext u
    change (physicalRescaledNormalSet δ ε).indicator
      (fun v => rescaledOneCircleLikelihoodIntegrand κ r ε (0, v)) u = _
    unfold physicalRescaledNormalSet
    have hmem : |ε * u| ≤ δ ↔ u ∈ Icc (-δ / ε) (δ / ε) := by
      rw [abs_le]
      constructor
      · rintro ⟨hl, hu⟩
        constructor
        · apply (div_le_iff₀ hε).2
          simpa [mul_comm] using hl
        · exact (le_div_iff₀ hε).2 (by simpa [mul_comm] using hu)
      · rintro ⟨hl, hu⟩
        constructor
        · have := (div_le_iff₀ hε).1 hl
          simpa [mul_comm] using this
        · have := (le_div_iff₀ hε).1 hu
          simpa [mul_comm] using this
    by_cases hu : u ∈ Icc (-δ / ε) (δ / ε)
    · have huPhys : u ∈ physicalRescaledNormalSet δ ε := hmem.mpr hu
      have huRaw : u ∈ {v : ℝ | |ε * v| ≤ δ} := huPhys
      rw [Set.indicator_of_mem huRaw, Set.indicator_of_mem hu]
      apply rescaledOneCircleLikelihoodIntegrand_axis_eq hε
      have huLower : -δ ≤ ε * u := (abs_le.mp (hmem.mpr hu)).1
      linarith
    · have huPhys : u ∉ physicalRescaledNormalSet δ ε :=
        fun h => hu (hmem.mp h)
      have huRaw : u ∉ {v : ℝ | |ε * v| ≤ δ} := huPhys
      rw [Set.indicator_of_notMem huRaw, Set.indicator_of_notMem hu]
  rw [hnormal, MeasureTheory.integral_indicator measurableSet_Icc]
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le ha]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.mul_integral_comp_add_mul]
  have hleft : r + ε * (-δ / ε) = r - δ := by
    field_simp [ne_of_gt hε]
    ring
  have hright : r + ε * (δ / ε) = r + δ := by
    field_simp [ne_of_gt hε]
  rw [hleft, hright, intervalIntegral.integral_of_le (by linarith)]
  rw [integral_Ioc_eq_integral_Ioo]

/-- Each actual source-set summand is exactly the previously controlled
normal-coordinate full-circle contribution.  This is the missing termwise
change-of-variables bridge between the posterior decomposition and Tannery. -/
theorem physicalIntegerCircleSourceTubeContribution_eq_coordinate
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (n : ℤ)
    (hR : 0 < integerCausticRadiusSq κ n) :
    physicalIntegerCircleSourceTubeContribution κ hκ n ε =
      physicalIntegerCircleTubeContribution κ hκ n ε := by
  let r := Real.sqrt (integerCausticRadiusSq κ n)
  let δ := physicalIntegerCircleTubeWidth κ hκ n
  have hr : 0 < r := Real.sqrt_pos.2 hR
  rcases physicalIntegerCircleTubeWidth_spec hκ n hR with
    ⟨hδ, hδHalf, _hδLattice, _hInt, _hMaj⟩
  have hδ' : 0 < δ := by simpa [δ] using hδ
  have hδHalf' : δ ≤ r / 2 := by simpa [δ, r] using hδHalf
  rw [sourceTubeContribution_eq_volume hκ n]
  unfold physicalIntegerCircleSourceTube
  rw [dif_pos hR]
  calc
    (∫ x in {x : ℝ × ℝ | |Real.sqrt (radiusSquared x) - r| < δ},
        midpointRescaledDenominatorLebesgueIntegrand κ ε x ∂volume) =
        (2 * Real.pi) *
          ∫ q in Ioo (r - δ) (r + δ),
            midpointRescaledDenominatorRadialIntegrand κ ε q ∂volume :=
      integral_radialSourceTube_eq_two_pi_mul_radial hr hδ' hδHalf' κ ε
    _ = (2 * Real.pi) * physicalTubeNormalContribution κ r δ 0 ε := by
      rw [integral_radialTube_eq_rescaledNormal hε hδ' hδHalf' hr,
        physicalTubeNormalContribution]
    _ = fullAngularPhysicalTubeContribution κ r δ ε :=
      (fullAngularPhysicalTubeContribution_eq (ne_of_gt hε) κ r δ).symm
    _ = physicalIntegerCircleTubeContribution κ hκ n ε := by
      rw [physicalIntegerCircleTubeContribution, if_pos hR]

theorem physicalIntegerCircleSourceTubeContribution_eq_coordinate_all
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (n : ℤ) :
    physicalIntegerCircleSourceTubeContribution κ hκ n ε =
      physicalIntegerCircleTubeContribution κ hκ n ε := by
  by_cases hR : 0 < integerCausticRadiusSq κ n
  · exact physicalIntegerCircleSourceTubeContribution_eq_coordinate
      hκ hε n hR
  · unfold physicalIntegerCircleSourceTubeContribution
      physicalIntegerCircleSourceTube physicalIntegerCircleTubeContribution
    simp [hR]

/-- The actual measurable source-tube series is termwise identical to the
coordinate-space integer-circle series.  No asymptotic limit or posterior
normalization is used here: this is an exact change-of-variables identity at
every positive noise scale. -/
theorem physicalCausticSourceTubeSeries_eq_coordinateSeries
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    physicalCausticSourceTubeSeries κ hκ ε =
      ∑' n : ℤ, physicalIntegerCircleTubeContribution κ hκ n ε := by
  unfold physicalCausticSourceTubeSeries
  apply tsum_congr
  intro n
  exact physicalIntegerCircleSourceTubeContribution_eq_coordinate_all
    hκ hε n

/-! ## Exact reindexing to the existing Tannery series

The source decomposition is naturally indexed by `ℤ`, whereas the previously
proved Tannery theorem uses a finite negative prefix and a `ℕ`-indexed
positive tail.  The following lemmas prove that these are the same series;
the zero phase is counted only once. -/

theorem physicalIntegerCircleTubeWidth_ofNat
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    physicalIntegerCircleTubeWidth κ hκ (n : ℤ) =
      positiveCircleTubeWidth κ hκ n := by
  unfold physicalIntegerCircleTubeWidth positiveCircleTubeWidth
  have hR : 0 < positiveCausticRadiusSq κ n := by
    linarith [positiveCausticRadiusSq_ge_four hκ n]
  simp only [integerCausticRadiusSq_ofNat, dif_pos hR]

theorem physicalIntegerCircleTubeContribution_ofNat
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) (ε : ℝ) :
    physicalIntegerCircleTubeContribution κ hκ (n : ℤ) ε =
      positiveCirclePhysicalTubeContribution κ hκ n ε := by
  rw [physicalIntegerCircleTubeContribution]
  have hR : 0 < positiveCausticRadiusSq κ n := by
    linarith [positiveCausticRadiusSq_ge_four hκ n]
  simp only [integerCausticRadiusSq_ofNat, if_pos hR,
    positiveCirclePhysicalTubeContribution]
  rw [physicalIntegerCircleTubeWidth_ofNat hκ n]

/-- Natural-number labels of the finite strictly negative physical prefix. -/
def negativePhysicalPhaseNatFinset
    (κ : ℝ) (hκ : 0 < κ) : Finset ℕ :=
  (negativePhysicalPhaseFinset κ hκ).image Int.natAbs

theorem zero_not_mem_negativePhysicalPhaseNatFinset
    {κ : ℝ} (hκ : 0 < κ) :
    0 ∉ negativePhysicalPhaseNatFinset κ hκ := by
  intro h
  rw [negativePhysicalPhaseNatFinset, Finset.mem_image] at h
  rcases h with ⟨z, hz, habs⟩
  have hzneg := (mem_negativePhysicalPhaseFinset_iff hκ z).mp hz |>.1
  have hz0 : z ≠ 0 := ne_of_lt hzneg
  have habspos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
  omega

/-- The finite negative-prefix sum is invariant under the exact
`z ↦ natAbs z` reindexing. -/
theorem negativePhysicalTubeTotal_eq_sum_negNat
    {κ ε : ℝ} (hκ : 0 < κ) :
    negativePhysicalTubeTotal κ hκ ε =
      ∑ n ∈ negativePhysicalPhaseNatFinset κ hκ,
        physicalIntegerCircleTubeContribution κ hκ (-(n : ℤ)) ε := by
  unfold negativePhysicalTubeTotal negativePhysicalPhaseNatFinset
  apply Finset.sum_bij (fun z _ => z.natAbs)
  · intro z hz
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have hz₁le := ((mem_negativePhysicalPhaseFinset_iff hκ z₁).mp hz₁).1.le
    have hz₂le := ((mem_negativePhysicalPhaseFinset_iff hκ z₂).mp hz₂).1.le
    have hcast₁ := Int.ofNat_natAbs_of_nonpos hz₁le
    have hcast₂ := Int.ofNat_natAbs_of_nonpos hz₂le
    rw [heq] at hcast₁
    omega
  · intro n hn
    rw [Finset.mem_image] at hn
    rcases hn with ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · intro z hz
    have hzle : z ≤ 0 :=
      ((mem_negativePhysicalPhaseFinset_iff hκ z).mp hz).1.le
    have hcast := Int.ofNat_natAbs_of_nonpos hzle
    congr 2
    omega

private theorem negNatContribution_eq_zero_of_not_mem
    {κ ε : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn : n ∉ insert 0 (negativePhysicalPhaseNatFinset κ hκ)) :
    physicalIntegerCircleTubeContribution κ hκ (-(n : ℤ)) ε = 0 := by
  have hn0 : n ≠ 0 := by
    intro hzero
    subst n
    exact hn (Finset.mem_insert_self 0 _)
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hnnot : n ∉ negativePhysicalPhaseNatFinset κ hκ := by
    intro hmem
    exact hn (Finset.mem_insert_of_mem hmem)
  have hR : ¬ 0 < integerCausticRadiusSq κ (-(n : ℤ)) := by
    intro hR
    have hzmem : (-(n : ℤ)) ∈ negativePhysicalPhaseFinset κ hκ :=
      (mem_negativePhysicalPhaseFinset_iff hκ (-(n : ℤ))).mpr
        ⟨by
          have hnposZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hnpos
          omega, hR⟩
    apply hnnot
    rw [negativePhysicalPhaseNatFinset, Finset.mem_image]
    exact ⟨-(n : ℤ), hzmem, by simp⟩
  simp [physicalIntegerCircleTubeContribution, hR]

theorem tsum_negativeIntegerCircleContribution_eq
    {κ ε : ℝ} (hκ : 0 < κ) :
    (∑' n : ℕ,
        physicalIntegerCircleTubeContribution κ hκ (-(n : ℤ)) ε) =
      physicalIntegerCircleTubeContribution κ hκ 0 ε +
        negativePhysicalTubeTotal κ hκ ε := by
  rw [tsum_eq_sum (fun n hn =>
    negNatContribution_eq_zero_of_not_mem hκ hn)]
  rw [Finset.sum_insert
    (zero_not_mem_negativePhysicalPhaseNatFinset hκ)]
  rw [negativePhysicalTubeTotal_eq_sum_negNat hκ]
  simp

theorem summable_physicalIntegerCircleTubeContribution_ofNat
    {κ ε : ℝ} (hκ : 0 < κ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Summable (fun n : ℕ =>
      physicalIntegerCircleTubeContribution κ hκ (n : ℤ) ε) := by
  have hbase : Summable (fun n : ℕ =>
      physicalCircleFullPhaseMajorant κ (n : ℤ)) :=
    summable_physicalCircleFullPhaseMajorant_ofNat hκ
  apply Summable.of_norm_bounded hbase
  intro n
  rw [physicalIntegerCircleTubeContribution_ofNat hκ n ε]
  exact norm_positiveCirclePhysicalTubeContribution_le hκ n hε

theorem summable_physicalIntegerCircleTubeContribution_negNat
    {κ ε : ℝ} (hκ : 0 < κ) :
    Summable (fun n : ℕ =>
      physicalIntegerCircleTubeContribution κ hκ (-(n : ℤ)) ε) := by
  apply summable_of_hasFiniteSupport
  exact (Finset.finite_toSet
    (insert 0 (negativePhysicalPhaseNatFinset κ hκ))).subset
      (fun n hnSupport => by
        by_contra hn
        exact hnSupport (negNatContribution_eq_zero_of_not_mem hκ hn))

/-- Exact equality between the integer-indexed coordinate series and the
finite-negative-plus-positive series used by the Tannery limit theorem. -/
theorem coordinateSeries_eq_fullPhysicalIntegerPhaseTubeSeries
    {κ ε : ℝ} (hκ : 0 < κ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    (∑' n : ℤ, physicalIntegerCircleTubeContribution κ hκ n ε) =
      fullPhysicalIntegerPhaseTubeSeries κ hκ ε := by
  let f : ℤ → ℝ := fun n =>
    physicalIntegerCircleTubeContribution κ hκ n ε
  have hpos : Summable (fun n : ℕ => f (n : ℤ)) :=
    summable_physicalIntegerCircleTubeContribution_ofNat hκ hε
  have hneg : Summable (fun n : ℕ => f (-(n : ℤ))) :=
    summable_physicalIntegerCircleTubeContribution_negNat hκ
  rw [show (∑' n : ℤ,
      physicalIntegerCircleTubeContribution κ hκ n ε) =
    ∑' n : ℤ, f n by rfl]
  rw [hpos.tsum_of_nat_of_neg hneg]
  have hnegEq :=
    tsum_negativeIntegerCircleContribution_eq (κ := κ) (ε := ε) hκ
  change (∑' n : ℕ, f (-(n : ℤ))) =
      f 0 + negativePhysicalTubeTotal κ hκ ε at hnegEq
  rw [hnegEq]
  unfold fullPhysicalIntegerPhaseTubeSeries
  have hposEq : (∑' n : ℕ, f (n : ℤ)) =
      ∑' n : ℕ, positiveCirclePhysicalTubeContribution κ hκ n ε := by
    apply tsum_congr
    intro n
    exact physicalIntegerCircleTubeContribution_ofNat hκ n ε
  rw [hposEq]
  ring

/-- Final exact finite-noise bridge from the measurable source-tube series
to the already controlled Tannery object. -/
theorem physicalCausticSourceTubeSeries_eq_fullPhysicalIntegerPhaseTubeSeries
    {κ ε : ℝ} (hκ : 0 < κ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    physicalCausticSourceTubeSeries κ hκ ε =
      fullPhysicalIntegerPhaseTubeSeries κ hκ ε := by
  rw [physicalCausticSourceTubeSeries_eq_coordinateSeries hκ hε.1,
    coordinateSeries_eq_fullPhysicalIntegerPhaseTubeSeries hκ hε]

/-- Tannery now applies to the actual measurable source-tube series, rather
than only to a separately defined coordinate-space series. -/
theorem physicalCausticSourceTubeSeries_tendsto
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (physicalCausticSourceTubeSeries κ hκ)
      (𝓝[>] 0) (𝓝 (fullPhysicalIntegerPhaseTubeLimit κ hκ)) := by
  apply (fullPhysicalIntegerPhaseTubeSeries_tendsto hκ).congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with ε hε
  exact (physicalCausticSourceTubeSeries_eq_fullPhysicalIntegerPhaseTubeSeries
    hκ hε).symm

end

end VPSP.RadialTwistMidpointCausticTubePolarBridge

#print axioms VPSP.RadialTwistMidpointCausticTubePolarBridge.integral_radialTube_eq_rescaledNormal
#print axioms VPSP.RadialTwistMidpointCausticTubePolarBridge.physicalIntegerCircleSourceTubeContribution_eq_coordinate_all
#print axioms VPSP.RadialTwistMidpointCausticTubePolarBridge.physicalCausticSourceTubeSeries_eq_coordinateSeries
#print axioms VPSP.RadialTwistMidpointCausticTubePolarBridge.physicalCausticSourceTubeSeries_eq_fullPhysicalIntegerPhaseTubeSeries
#print axioms VPSP.RadialTwistMidpointCausticTubePolarBridge.physicalCausticSourceTubeSeries_tendsto
