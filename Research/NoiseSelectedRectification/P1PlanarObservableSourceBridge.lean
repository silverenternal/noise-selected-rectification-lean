import Research.NoiseSelectedRectification.P1PlanarObservableTubeLaw
import Research.NoiseSelectedRectification.RadialTwistMidpointCausticTubePolarBridge
import Research.NoiseSelectedRectification.RadialTwistMidpointOneCircleAngularLift

/-!
# Source-measure boundary for planar tube observables

The one-circle planar numerator theorem is expressed in normal coordinates.
This module begins the separate, exact bridge back to the actual posterior
source measure.  Keeping this bridge explicit prevents a coordinate-space
limit from being mistaken for a posterior-law statement.
-/

namespace VPSP.P1PlanarObservableSourceBridge

open Filter Topology Real Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistMidpointCausticTubeCoordinates
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistMidpointOneCircleAngularLift
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistMidpointCircleSeriesTannery
open VPSP.RadialTwistMidpointCausticTubePolarBridge
open VPSP.P1PlanarObservableTubeLaw

noncomputable section

/-- Actual source-measure numerator of one selected physical tube. -/
def physicalIntegerCircleSourceTubeTestContribution
    (test : (ℝ × ℝ) → ℝ) (κ : ℝ) (hκ : 0 < κ) (n : ℤ) (ε : ℝ) : ℝ :=
  ∫ x in physicalIntegerCircleSourceTube κ hκ n,
    test x * midpointRescaledDenominatorIntegrand κ ε x
    ∂standardGaussianMeasure

/-- Lebesgue-density form of the same actual source-tube test numerator. -/
def midpointRescaledDenominatorTestLebesgueIntegrand
    (test : (ℝ × ℝ) → ℝ) (κ ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  test x * midpointRescaledDenominatorLebesgueIntegrand κ ε x

/-- This is only a measure-conversion equality: it retains the exact physical
source tube, test, and finite-noise likelihood.  No polar substitution or
small-noise limit is used. -/
theorem physicalIntegerCircleSourceTubeTestContribution_eq_volume
    (test : (ℝ × ℝ) → ℝ) {κ ε : ℝ} (hκ : 0 < κ) (n : ℤ) :
    physicalIntegerCircleSourceTubeTestContribution test κ hκ n ε =
      ∫ x in physicalIntegerCircleSourceTube κ hκ n,
        midpointRescaledDenominatorTestLebesgueIntegrand test κ ε x ∂volume := by
  let S := physicalIntegerCircleSourceTube κ hκ n
  have hS : MeasurableSet S :=
    measurableSet_physicalIntegerCircleSourceTube hκ n
  have htop : ∀ᵐ x ∂(volume.restrict S),
      standardGaussianDensity x < ⊤ :=
    Filter.Eventually.of_forall fun x => by
      simp [standardGaussianDensity]
  unfold physicalIntegerCircleSourceTubeTestContribution
    standardGaussianMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    standardGaussianDensity_measurable htop _ hS]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  unfold midpointRescaledDenominatorTestLebesgueIntegrand
    midpointRescaledDenominatorLebesgueIntegrand
  simp [smul_eq_mul]
  ring

/-- Exact polar-coordinate form of a test-weighted physical source annulus.

Unlike the earlier radial bridge, the test is not assumed rotation invariant:
the angular dependence remains inside the polar integrand.  Thus this is the
first source-space equality that can support a genuine planar posterior-law
test, rather than only a scalar denominator calculation. -/
theorem integral_planarSourceTube_eq_polar
    {r δ : ℝ} (_hr : 0 < r) (hδ : 0 < δ) (hδHalf : δ ≤ r / 2)
    (test : (ℝ × ℝ) → ℝ) (κ ε : ℝ) :
    (∫ x in {x : ℝ × ℝ |
        |Real.sqrt (radiusSquared x) - r| < δ},
        midpointRescaledDenominatorTestLebesgueIntegrand test κ ε x ∂volume) =
      ∫ p in Ioo (r - δ) (r + δ) ×ˢ Ioo (-Real.pi) Real.pi,
        test (polarCoord.symm p) *
          midpointRescaledDenominatorRadialIntegrand κ ε p.1 ∂volume := by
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
          (midpointRescaledDenominatorTestLebesgueIntegrand test κ ε)
          (polarCoord.symm p) ∂volume) =
        ∫ p in P,
          test (polarCoord.symm p) *
            midpointRescaledDenominatorRadialIntegrand κ ε p.1 ∂volume := by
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
            show midpointRescaledDenominatorTestLebesgueIntegrand test κ ε
                (polarCoord.symm p) =
                test (polarCoord.symm p) *
                  midpointRescaledDenominatorLebesgueIntegrand κ ε
                    (polarCoord.symm p) by
              rfl]
          calc
            p.1 * (test (polarCoord.symm p) *
                midpointRescaledDenominatorLebesgueIntegrand κ ε
                  (polarCoord.symm p)) =
                test (polarCoord.symm p) *
                  (p.1 * midpointRescaledDenominatorLebesgueIntegrand κ ε
                    (polarCoord.symm p)) := by ring
            _ = test (polarCoord.symm p) *
                midpointRescaledDenominatorRadialIntegrand κ ε p.1 := by
              rw [polar_midpointRescaledDenominatorLebesgueIntegrand_eq_radial
                hpq κ ε p.2]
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
    _ = ∫ p in Ioo (r - δ) (r + δ) ×ˢ Ioo (-Real.pi) Real.pi,
        test (polarCoord.symm p) *
          midpointRescaledDenominatorRadialIntegrand κ ε p.1 ∂volume := by
      rfl

/-- Affine radial substitution for one arbitrary angular ray of a planar
observable.  The finite-noise test remains evaluated at the actual source
coordinate.  This is the nonradial analogue of the scalar normal-coordinate
bridge; it does not rely on rotational invariance of `test`. -/
theorem integral_planarPolarRay_eq_rescaledNormal
    {κ r δ ε : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδHalf : δ ≤ r / 2)
    (hr : 0 < r) (test : (ℝ × ℝ) → ℝ) (φ : ℝ) :
    (∫ q in Ioo (r - δ) (r + δ),
        test (polarCoord.symm (q, φ)) *
          midpointRescaledDenominatorRadialIntegrand κ ε q ∂volume) =
      ∫ u : ℝ, planarObservableTubeNormalIntegrand test κ r δ φ ε u ∂volume := by
  have hdivpos : 0 < δ / ε := div_pos hδ hε
  have hnegDiv : -δ / ε = -(δ / ε) := by ring
  have ha : -δ / ε ≤ δ / ε := by
    rw [hnegDiv]
    exact (neg_nonpos.mpr hdivpos.le).trans hdivpos.le
  have hrLower : 0 ≤ r - δ := by linarith
  have hnormal :
      (fun u : ℝ => planarObservableTubeNormalIntegrand test κ r δ φ ε u) =
        (Icc (-δ / ε) (δ / ε)).indicator
          (fun u => ε *
            (test (polarCoord.symm (r + ε * u, φ)) *
              midpointRescaledDenominatorRadialIntegrand κ ε (r + ε * u))) := by
    funext u
    change (physicalRescaledNormalSet δ ε).indicator
      (fun v => test (causticTubeCoordinate r (φ, ε * v)) *
        rescaledOneCircleLikelihoodIntegrand κ r ε (φ, v)) u = _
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
      have hcoord : causticTubeCoordinate r (φ, ε * u) =
          polarCoord.symm (r + ε * u, φ) := by
        rw [causticTubeCoordinate_eq_rotate_axis]
        ext <;> simp [polarCoord_symm_apply, rotate] <;> ring
      rw [hcoord,
        rescaledOneCircleLikelihoodIntegrand_independent (ne_of_gt hε) κ r φ u,
        rescaledOneCircleLikelihoodIntegrand_axis_eq hε]
      · ring
      · have huLower : -δ ≤ ε * u := (abs_le.mp (hmem.mpr hu)).1
        linarith
    · have huPhys : u ∉ physicalRescaledNormalSet δ ε :=
        fun h => hu (hmem.mp h)
      have huRaw : u ∉ {v : ℝ | |ε * v| ≤ δ} := huPhys
      rw [Set.indicator_of_notMem huRaw, Set.indicator_of_notMem hu]
  rw [hnormal, MeasureTheory.integral_indicator measurableSet_Icc]
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le ha]
  rw [intervalIntegral.integral_const_mul]
  have hleft : r + ε * (-δ / ε) = r - δ := by
    field_simp [ne_of_gt hε]
    ring
  have hright : r + ε * (δ / ε) = r + δ := by
    field_simp [ne_of_gt hε]
  calc
    (∫ q in Ioo (r - δ) (r + δ),
        test (polarCoord.symm (q, φ)) *
          midpointRescaledDenominatorRadialIntegrand κ ε q ∂volume) =
        ∫ q in r + ε * (-δ / ε)..r + ε * (δ / ε),
          test (polarCoord.symm (q, φ)) *
            midpointRescaledDenominatorRadialIntegrand κ ε q := by
      rw [hleft, hright, intervalIntegral.integral_of_le (by linarith)]
      rw [integral_Ioc_eq_integral_Ioo]
    _ = ε * ∫ u in -δ / ε..δ / ε,
        test (polarCoord.symm (r + ε * u, φ)) *
          midpointRescaledDenominatorRadialIntegrand κ ε (r + ε * u) := by
      rw [← intervalIntegral.mul_integral_comp_add_mul]

/-- The polar source numerator equals the angular integral of the exact
normal-coordinate numerator once the displayed compact-rectangle integrability
condition is available.  The condition is kept in the statement so Fubini is
an explicit mathematical obligation, not an unrecorded interchange of
integrals. -/
theorem integral_planarPolarTube_eq_normalIterated
    {κ r δ ε : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδHalf : δ ≤ r / 2)
    (hr : 0 < r) (test : (ℝ × ℝ) → ℝ)
    (hintegrable : IntegrableOn
      (fun p : ℝ × ℝ =>
        test (polarCoord.symm (p.2, p.1)) *
          midpointRescaledDenominatorRadialIntegrand κ ε p.2)
      (Ioo (-Real.pi) Real.pi ×ˢ Ioo (r - δ) (r + δ)) volume) :
    (∫ p in Ioo (r - δ) (r + δ) ×ˢ Ioo (-Real.pi) Real.pi,
        test (polarCoord.symm p) *
          midpointRescaledDenominatorRadialIntegrand κ ε p.1 ∂volume) =
      ∫ φ in Ioo (-Real.pi) Real.pi,
        ∫ u : ℝ, planarObservableTubeNormalIntegrand test κ r δ φ ε u
          ∂volume := by
  let Q : Set ℝ := Ioo (r - δ) (r + δ)
  let A : Set ℝ := Ioo (-Real.pi) Real.pi
  let f : ℝ × ℝ → ℝ := fun p =>
    test (polarCoord.symm p) * midpointRescaledDenominatorRadialIntegrand κ ε p.1
  have hswap :
      (fun p : ℝ × ℝ => f p.swap) =
        (fun p : ℝ × ℝ =>
          test (polarCoord.symm (p.2, p.1)) *
            midpointRescaledDenominatorRadialIntegrand κ ε p.2) := by
    funext p
    rfl
  have hprod : IntegrableOn (fun p : ℝ × ℝ => f p.swap) (A ×ˢ Q) volume := by
    simpa [A, Q, hswap] using hintegrable
  change (∫ p in Q ×ˢ A, f p ∂(volume.prod volume)) =
    ∫ φ in A,
      ∫ u : ℝ, planarObservableTubeNormalIntegrand test κ r δ φ ε u
        ∂volume ∂volume
  calc
    (∫ p in Q ×ˢ A, f p ∂volume) =
        ∫ p in A ×ˢ Q, f p.swap ∂(volume.prod volume) := by
      exact (MeasureTheory.setIntegral_prod_swap
        (μ := volume) (ν := volume) Q A f).symm
    _ = ∫ φ in A, ∫ q in Q, f (q, φ) ∂volume ∂volume := by
      rw [MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => f p.swap)]
      · rfl
      · simpa only [Measure.volume_eq_prod] using hprod
    _ = ∫ φ in A,
        ∫ u : ℝ, planarObservableTubeNormalIntegrand test κ r δ φ ε u
          ∂volume ∂volume := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun φ =>
        integral_planarPolarRay_eq_rescaledNormal hε hδ hδHalf hr test φ

/-- The explicit Fubini side condition above is automatic for a continuous
test at every positive refresh: the polar rectangle is bounded and the
finite-noise radial likelihood is continuous there.  It is exposed as a
separate lemma so the source-to-normal equality never hides an integrability
assumption. -/
theorem integrableOn_planarPolarTube_swapped
    {κ r δ ε : ℝ} (_hε : 0 < ε)
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test) :
    IntegrableOn
      (fun p : ℝ × ℝ =>
        test (polarCoord.symm (p.2, p.1)) *
          midpointRescaledDenominatorRadialIntegrand κ ε p.2)
      (Ioo (-Real.pi) Real.pi ×ˢ Ioo (r - δ) (r + δ)) volume := by
  have hradial : Continuous (fun q : ℝ =>
      midpointRescaledDenominatorRadialIntegrand κ ε q) := by
    unfold midpointRescaledDenominatorRadialIntegrand additiveGaussianKernelReal
      radiusSquared ouContractedInterpolation affineRadialTwist affineProfile radialTwist
    simp only [radiusSquared]
    fun_prop
  have hpolar : Continuous (fun p : ℝ × ℝ =>
      polarCoord.symm (p.2, p.1)) := by
    fun_prop
  have hcontinuous_integrand : Continuous (fun p : ℝ × ℝ =>
      test (polarCoord.symm (p.2, p.1)) *
        midpointRescaledDenominatorRadialIntegrand κ ε p.2) :=
    (hcontinuous.comp hpolar).mul (hradial.comp continuous_snd)
  exact (hcontinuous_integrand.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- **Exact planar source-to-normal bridge on one physical circle.**  For a
continuous test and positive noise, the real source-annulus numerator equals
the angular integral of the exact normal-coordinate numerator.  This is an
identity at finite noise, not an asymptotic replacement. -/
theorem integral_planarPolarTube_eq_normalIterated_of_continuous
    {κ r δ ε : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδHalf : δ ≤ r / 2)
    (hr : 0 < r) (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test) :
    (∫ p in Ioo (r - δ) (r + δ) ×ˢ Ioo (-Real.pi) Real.pi,
        test (polarCoord.symm p) *
          midpointRescaledDenominatorRadialIntegrand κ ε p.1 ∂volume) =
      ∫ φ in Ioo (-Real.pi) Real.pi,
        ∫ u : ℝ, planarObservableTubeNormalIntegrand test κ r δ φ ε u
          ∂volume := by
  exact integral_planarPolarTube_eq_normalIterated hε hδ hδHalf hr test
    (integrableOn_planarPolarTube_swapped hε test hcontinuous)

/-- One selected physical source circle has exactly the same finite-noise
planar-test numerator as its normal-coordinate representation.  The source
region, Gaussian prior density, polar Jacobian, affine normal rescaling, and
angular test dependence all remain explicit. -/
theorem physicalIntegerCircleSourceTubeTestContribution_eq_normalIterated
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (n : ℤ)
    (hR : 0 < integerCausticRadiusSq κ n)
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test) :
    physicalIntegerCircleSourceTubeTestContribution test κ hκ n ε =
      ∫ φ in Ioo (-Real.pi) Real.pi,
        ∫ u : ℝ,
          planarObservableTubeNormalIntegrand test κ
            (Real.sqrt (integerCausticRadiusSq κ n))
            (physicalIntegerCircleTubeWidth κ hκ n) φ ε u ∂volume := by
  let r := Real.sqrt (integerCausticRadiusSq κ n)
  let δ := physicalIntegerCircleTubeWidth κ hκ n
  have hr : 0 < r := Real.sqrt_pos.2 hR
  rcases physicalIntegerCircleTubeWidth_spec hκ n hR with
    ⟨hδ, hδHalf, _hδLattice, _hInt, _hMaj⟩
  have hδ' : 0 < δ := by simpa [δ] using hδ
  have hδHalf' : δ ≤ r / 2 := by simpa [δ, r] using hδHalf
  rw [physicalIntegerCircleSourceTubeTestContribution_eq_volume test hκ n]
  unfold physicalIntegerCircleSourceTube
  rw [dif_pos hR]
  calc
    (∫ x in {x : ℝ × ℝ | |Real.sqrt (radiusSquared x) - r| < δ},
        midpointRescaledDenominatorTestLebesgueIntegrand test κ ε x ∂volume) =
        ∫ p in Ioo (r - δ) (r + δ) ×ˢ Ioo (-Real.pi) Real.pi,
          test (polarCoord.symm p) *
            midpointRescaledDenominatorRadialIntegrand κ ε p.1 ∂volume :=
      integral_planarSourceTube_eq_polar hr hδ' hδHalf' test κ ε
    _ = ∫ φ in Ioo (-Real.pi) Real.pi,
        ∫ u : ℝ, planarObservableTubeNormalIntegrand test κ r δ φ ε u
          ∂volume :=
      integral_planarPolarTube_eq_normalIterated_of_continuous hε hδ' hδHalf'
        hr test hcontinuous

/-- The physical tube coordinate is genuinely periodic in its angular
coordinate; this is proved from the trigonometric definition rather than
identified only almost everywhere. -/
theorem causticTubeCoordinate_add_two_pi
    (r φ h : ℝ) :
    causticTubeCoordinate r (φ + 2 * Real.pi, h) =
      causticTubeCoordinate r (φ, h) := by
  unfold causticTubeCoordinate
  rw [Real.cos_add, Real.sin_add, Real.cos_two_pi, Real.sin_two_pi]
  ring_nf

/-- At every positive noise level, the exact planar tube integrand is
periodic in angle even for a non-radial test. -/
theorem planarObservableTubeNormalIntegrand_periodic
    {ε : ℝ} (hε : ε ≠ 0) (test : (ℝ × ℝ) → ℝ)
    (κ r δ u : ℝ) :
    Function.Periodic
      (fun φ : ℝ => planarObservableTubeNormalIntegrand test κ r δ φ ε u)
      (2 * Real.pi) := by
  intro φ
  unfold planarObservableTubeNormalIntegrand
  change (physicalRescaledNormalSet δ ε).indicator
      (fun v => test (causticTubeCoordinate r (φ + 2 * Real.pi, ε * v)) *
        rescaledOneCircleLikelihoodIntegrand κ r ε (φ + 2 * Real.pi, v)) u =
    (physicalRescaledNormalSet δ ε).indicator
      (fun v => test (causticTubeCoordinate r (φ, ε * v)) *
        rescaledOneCircleLikelihoodIntegrand κ r ε (φ, v)) u
  by_cases hu : u ∈ physicalRescaledNormalSet δ ε
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
      causticTubeCoordinate_add_two_pi,
      rescaledOneCircleLikelihoodIntegrand_independent hε κ r (φ + 2 * Real.pi) u,
      rescaledOneCircleLikelihoodIntegrand_independent hε κ r φ u]
  · simp [hu]

/-- The angularly integrated normal numerator has the same exact period. -/
theorem planarObservableTubeNormalContribution_periodic
    {ε : ℝ} (hε : ε ≠ 0) (test : (ℝ × ℝ) → ℝ)
    (κ r δ : ℝ) :
    Function.Periodic
      (fun φ : ℝ => planarObservableTubeNormalContribution test κ r δ φ ε)
      (2 * Real.pi) := by
  intro φ
  unfold planarObservableTubeNormalContribution
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun u =>
    planarObservableTubeNormalIntegrand_periodic hε test κ r δ u φ

/-- The two standard angular fundamental domains give identical normal-tube
numerators.  This keeps the source bridge's `(-pi,pi)` polar chart compatible
with the existing `(0,2pi]` full-circle DCT convention. -/
theorem normalIteratedContribution_negativePi_eq_zero
    {ε : ℝ} (hε : ε ≠ 0) (test : (ℝ × ℝ) → ℝ)
    (κ r δ : ℝ) :
    (∫ φ in Ioo (-Real.pi) Real.pi,
      planarObservableTubeNormalContribution test κ r δ φ ε ∂volume) =
      ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
        planarObservableTubeNormalContribution test κ r δ φ ε ∂volume := by
  let g : ℝ → ℝ := fun φ =>
    planarObservableTubeNormalContribution test κ r δ φ ε
  have hperiodic : Function.Periodic g (2 * Real.pi) :=
    planarObservableTubeNormalContribution_periodic hε test κ r δ
  have hinterval : (∫ φ in -Real.pi..Real.pi, g φ) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, g φ := by
    have h := hperiodic.intervalIntegral_add_eq (-Real.pi) 0
    convert h using 1 <;> ring
  calc
    (∫ φ in Ioo (-Real.pi) Real.pi, g φ ∂volume) =
        ∫ φ in Ioc (-Real.pi) Real.pi, g φ ∂volume :=
      integral_Ioc_eq_integral_Ioo.symm
    _ = ∫ φ in -Real.pi..Real.pi, g φ := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    _ = ∫ φ in (0 : ℝ)..2 * Real.pi, g φ := hinterval
    _ = ∫ φ in Ioc (0 : ℝ) (2 * Real.pi), g φ ∂volume := by
      rw [intervalIntegral.integral_of_le (by positivity)]
    _ = ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
        planarObservableTubeNormalContribution test κ r δ φ ε ∂volume := by
      rfl

/-- The existing two-dimensional full-circle normal integral is exactly its
iterated angular/normal form at finite positive noise.  This explicit Fubini
bridge connects the source bridge to the already-proved product-measure DCT
module without treating the two representations as definitionally equal. -/
theorem planarObservableFullCircleTubeContribution_eq_normalIterated
    {κ r δ ε : ℝ} (hε : 0 < ε)
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test) :
    planarObservableFullCircleTubeContribution test κ r δ ε =
      ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
        ∫ u : ℝ, planarObservableTubeNormalIntegrand test κ r δ φ ε u
          ∂volume := by
  let A : Set ℝ := Ioc (0 : ℝ) (2 * Real.pi)
  let U : Set ℝ := physicalRescaledNormalSet δ ε
  let raw : ℝ × ℝ → ℝ := fun p =>
    test (causticTubeCoordinate r (p.1, ε * p.2)) *
      rescaledOneCircleLikelihoodIntegrand κ r ε p
  let g : ℝ × ℝ → ℝ := fun p =>
    circleAngleIndicator p.1 *
      planarObservableTubeNormalIntegrand test κ r δ p.1 ε p.2
  have hU : U = Icc (-δ / ε) (δ / ε) := by
    ext u
    unfold U physicalRescaledNormalSet
    change |ε * u| ≤ δ ↔ u ∈ Icc (-δ / ε) (δ / ε)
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
  have hraw_continuous : Continuous raw := by
    apply (hcontinuous.comp ?_).mul
      (continuous_rescaledOneCircleLikelihoodIntegrand_of_ne (ne_of_gt hε) κ r)
    unfold causticTubeCoordinate
    fun_prop
  have hraw_integrableOn : IntegrableOn raw (A ×ˢ U) volume := by
    rw [hU]
    exact (hraw_continuous.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self (fun _ hu => hu))
  have hAU : MeasurableSet (A ×ˢ U) :=
    measurableSet_Ioc.prod (measurableSet_physicalRescaledNormalSet δ ε)
  have hg_eq : g = (A ×ˢ U).indicator raw := by
    funext p
    unfold g raw A U circleAngleIndicator planarObservableTubeNormalIntegrand
    by_cases hA : p.1 ∈ Ioc (0 : ℝ) (2 * Real.pi)
    · by_cases hU' : p.2 ∈ physicalRescaledNormalSet δ ε <;> simp [hA, hU']
    · simp [hA]
  have hg : Integrable g volume := by
    rw [hg_eq]
    exact hraw_integrableOn.integrable_indicator hAU
  have hgprod : Integrable g (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hg
  have hinner : ∀ φ : ℝ,
      (∫ u : ℝ, g (φ, u) ∂volume) =
        circleAngleIndicator φ *
          planarObservableTubeNormalContribution test κ r δ φ ε := by
    intro φ
    unfold g planarObservableTubeNormalContribution
    rw [← MeasureTheory.integral_const_mul]
  unfold planarObservableFullCircleTubeContribution
  change (∫ p : ℝ × ℝ, g p ∂volume) = _
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod g hgprod]
  calc
    (∫ φ : ℝ, ∫ u : ℝ, g (φ, u) ∂volume ∂volume) =
        ∫ φ : ℝ, circleAngleIndicator φ *
          planarObservableTubeNormalContribution test κ r δ φ ε ∂volume := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall hinner
    _ = ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
        planarObservableTubeNormalContribution test κ r δ φ ε ∂volume := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with φ
      unfold circleAngleIndicator
      by_cases hφ : φ ∈ Ioc (0 : ℝ) (2 * Real.pi) <;> simp [hφ]

/-- The real source-annulus numerator and the existing full-circle
product-coordinate numerator are exactly identical for every positive noise
level and every continuous planar test.  This removes the final one-circle
representation ambiguity before the countable Tannery step. -/
theorem physicalIntegerCircleSourceTubeTestContribution_eq_fullCoordinate
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (n : ℤ)
    (hR : 0 < integerCausticRadiusSq κ n)
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test) :
    physicalIntegerCircleSourceTubeTestContribution test κ hκ n ε =
      planarObservableFullCircleTubeContribution test κ
        (Real.sqrt (integerCausticRadiusSq κ n))
        (physicalIntegerCircleTubeWidth κ hκ n) ε := by
  let r := Real.sqrt (integerCausticRadiusSq κ n)
  let δ := physicalIntegerCircleTubeWidth κ hκ n
  have hnegative := physicalIntegerCircleSourceTubeTestContribution_eq_normalIterated
    hκ hε n hR test hcontinuous
  have hnegative' :
      physicalIntegerCircleSourceTubeTestContribution test κ hκ n ε =
        ∫ φ in Ioo (-Real.pi) Real.pi,
          planarObservableTubeNormalContribution test κ r δ φ ε ∂volume := by
    simpa [r, δ, planarObservableTubeNormalContribution] using hnegative
  have hperiod := normalIteratedContribution_negativePi_eq_zero
    (ne_of_gt hε) test κ r δ
  have hfull := planarObservableFullCircleTubeContribution_eq_normalIterated
    (κ := κ) (r := r) (δ := δ) hε test hcontinuous
  have hfull' :
      planarObservableFullCircleTubeContribution test κ r δ ε =
        ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
          planarObservableTubeNormalContribution test κ r δ φ ε ∂volume := by
    simpa [planarObservableTubeNormalContribution] using hfull
  change physicalIntegerCircleSourceTubeTestContribution test κ hκ n ε =
    planarObservableFullCircleTubeContribution test κ r δ ε
  rw [hnegative', hperiod]
  exact hfull'.symm

end

end VPSP.P1PlanarObservableSourceBridge

#print axioms VPSP.P1PlanarObservableSourceBridge.physicalIntegerCircleSourceTubeTestContribution_eq_volume
#print axioms VPSP.P1PlanarObservableSourceBridge.integral_planarSourceTube_eq_polar
#print axioms VPSP.P1PlanarObservableSourceBridge.integral_planarPolarRay_eq_rescaledNormal
#print axioms VPSP.P1PlanarObservableSourceBridge.integral_planarPolarTube_eq_normalIterated
#print axioms VPSP.P1PlanarObservableSourceBridge.integrableOn_planarPolarTube_swapped
#print axioms VPSP.P1PlanarObservableSourceBridge.integral_planarPolarTube_eq_normalIterated_of_continuous
#print axioms VPSP.P1PlanarObservableSourceBridge.physicalIntegerCircleSourceTubeTestContribution_eq_normalIterated
#print axioms VPSP.P1PlanarObservableSourceBridge.causticTubeCoordinate_add_two_pi
#print axioms VPSP.P1PlanarObservableSourceBridge.planarObservableTubeNormalIntegrand_periodic
#print axioms VPSP.P1PlanarObservableSourceBridge.normalIteratedContribution_negativePi_eq_zero
#print axioms VPSP.P1PlanarObservableSourceBridge.planarObservableFullCircleTubeContribution_eq_normalIterated
#print axioms VPSP.P1PlanarObservableSourceBridge.physicalIntegerCircleSourceTubeTestContribution_eq_fullCoordinate
