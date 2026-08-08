import Research.NoiseSelectedRectification.RadialTwistCausticLaw
import Research.NoiseSelectedRectification.PlanarEnergyNormBridge
import Research.NoiseSelectedRectification.ConditionalExpectationTailContraction
import Research.NoiseSelectedRectification.GaussianRadialTwistFlow

/-!
# Radial-twist weighted tail displacement

This file specializes the generic LC3 conditional-expectation contraction to
the actual planar Gaussian radial-twist **displacement**.  The first atom is the
exact weighted tail moment.  The second atom bounds the product-norm energy of
that displacement by Euclidean `radiusSquared` energy. The final atom divides
by the perturbation amplitude and treats the resulting normalized radial
secant at its correct velocity scale. It does not identify a moving-tail
conditional expectation with a spatially regular rectification velocity.

The distinction matters: Mathlib's norm on `ℝ × ℝ` is the product max norm,
whereas `radiusSquared z = z.1^2 + z.2^2` is Euclidean energy.  We cross that
boundary only through `PlanarEnergyNormBridge`.

Nothing below controls a spatial derivative of a conditional expectation or
implies ODE/RLF uniqueness.
-/

namespace VPSP.RadialTwistTailVelocity

open MeasureTheory Real Set Filter Topology Asymptotics
open scoped ENNReal MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCausticLaw
open VPSP.PlanarEnergyNormBridge
open VPSP.GaussianRadialTwistFlow

noncomputable section

private def weightedPolarGaussianIntegrand (p : ℝ × ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * p.1 ^ 3 * Real.exp (-(p.1 ^ 2) / 2)

private def cubicVelocityPolarGaussianIntegrand (p : ℝ × ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * p.1 ^ 3 * (p.1 ^ 2 - 4) ^ 2 *
    Real.exp (-(p.1 ^ 2) / 2)

/-- Exact one-dimensional weighted radial tail integral. -/
theorem radialGaussianThirdMoment_Ioi (a : ℝ) :
    ∫ r : ℝ in Ioi a, r ^ 3 * Real.exp (-(r ^ 2) / 2) =
      (a ^ 2 + 2) * Real.exp (-(a ^ 2) / 2) := by
  have hd : ∀ x : ℝ,
      HasDerivAt
        (fun y : ℝ => -(y ^ 2 + 2) * Real.exp (-(y ^ 2) / 2))
        (x ^ 3 * Real.exp (-(x ^ 2) / 2)) x := by
    intro x
    have hpoly : HasDerivAt (fun y : ℝ => -(y ^ 2 + 2)) (-2 * x) x := by
      have h := (hasDerivAt_pow 2 x).neg.sub_const 2
      have heq : (fun y : ℝ => -(y ^ 2 + 2)) = fun y => -y ^ 2 - 2 := by
        funext y
        ring
      rw [heq]
      apply h.congr_deriv
      simp
    have hinner : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
      have hraw := (hasDerivAt_pow 2 x).neg.div_const 2
      apply hraw.congr_deriv
      ring
    have h := hpoly.mul hinner.exp
    apply h.congr_deriv
    ring
  have hi : IntegrableOn (fun x : ℝ => x ^ 3 * Real.exp (-(x ^ 2) / 2)) (Ioi a) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq
      (s := (3 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have heq : Integrable (fun x : ℝ => x ^ 3 * Real.exp (-(x ^ 2) / 2)) := by
      apply h.congr
      filter_upwards with x
      rw [show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2) / 2 by ring]
      exact congrArg (fun q : ℝ => q * Real.exp (-(x ^ 2) / 2))
        (Real.rpow_natCast x 3)
    exact heq.integrableOn
  have ht : Tendsto
      (fun y : ℝ => -(y ^ 2 + 2) * Real.exp (-(y ^ 2) / 2)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun y : ℝ => Real.exp (-(1 / 2) * y)) atTop (𝓝 0) := by
      exact Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0))
    have ht2r : Tendsto
        (fun y : ℝ => y ^ (2 : ℝ) * Real.exp (-(1 / 2) * y ^ 2))
        atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
        (s := (2 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_zero_of_tendsto hcomp
    have ht2 : Tendsto
        (fun y : ℝ => y ^ 2 * Real.exp (-(y ^ 2) / 2)) atTop (𝓝 0) := by
      apply ht2r.congr'
      filter_upwards with y
      rw [show -(1 / 2 : ℝ) * y ^ 2 = -(y ^ 2) / 2 by ring]
      exact congrArg (fun q : ℝ => q * Real.exp (-(y ^ 2) / 2))
        (Real.rpow_natCast y 2)
    have hsq : Tendsto (fun y : ℝ => -(y ^ 2) / 2) atTop atBot := by
      have h := (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
        (by norm_num : (-1 / 2 : ℝ) < 0)
      convert h using 1
      funext y
      ring
    have hzero : Tendsto (fun y : ℝ => Real.exp (-(y ^ 2) / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hsq
    have hsum : Tendsto
        (fun y : ℝ => -(y ^ 2 * Real.exp (-(y ^ 2) / 2)) -
          2 * Real.exp (-(y ^ 2) / 2)) atTop (𝓝 0) := by
      simpa using ht2.neg.sub (hzero.const_mul 2)
    apply hsum.congr'
    filter_upwards with y
    ring
  convert integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi ht using 1
  ring

private theorem integrable_pow_mul_standardRadialDecay (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-(x ^ 2) / 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq
    (s := (n : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))
  apply h.congr
  filter_upwards with x
  rw [show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2) / 2 by ring]
  exact congrArg (fun q : ℝ => q * Real.exp (-(x ^ 2) / 2))
    (Real.rpow_natCast x n)

private theorem tendsto_pow_mul_standardRadialDecay_atTop_zero (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun y : ℝ => Real.exp (-(1 / 2) * y)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0))
  have hrpow : Tendsto
      (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-(1 / 2) * x ^ 2))
      atTop (𝓝 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
      (s := (n : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_zero_of_tendsto hcomp
  apply hrpow.congr'
  filter_upwards with x
  rw [show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2) / 2 by ring]
  exact congrArg (fun q : ℝ => q * Real.exp (-(x ^ 2) / 2))
    (Real.rpow_natCast x n)

/-- Exact one-dimensional radial integral needed for the cubic infinitesimal
field.  The integrand is the Jacobian-weighted quantity
`r² (r²-4)²`, hence has radial power seven. -/
theorem radialGaussianCubicVelocityMoment_Ioi (a : ℝ) :
    ∫ r : ℝ in Ioi a,
        r ^ 3 * (r ^ 2 - 4) ^ 2 * Real.exp (-(r ^ 2) / 2) =
      (a ^ 6 - 2 * a ^ 4 + 8 * a ^ 2 + 16) *
        Real.exp (-(a ^ 2) / 2) := by
  have hd : ∀ x : ℝ,
      HasDerivAt
        (fun y : ℝ =>
          -(y ^ 6 - 2 * y ^ 4 + 8 * y ^ 2 + 16) *
            Real.exp (-(y ^ 2) / 2))
        (x ^ 3 * (x ^ 2 - 4) ^ 2 * Real.exp (-(x ^ 2) / 2)) x := by
    intro x
    have hpoly : HasDerivAt
        (fun y : ℝ => -(y ^ 6 - 2 * y ^ 4 + 8 * y ^ 2 + 16))
        (-(6 * x ^ 5 - 8 * x ^ 3 + 16 * x)) x := by
      have hbase := (((((hasDerivAt_pow 6 x).sub
        ((hasDerivAt_pow 4 x).const_mul 2)).add
          ((hasDerivAt_pow 2 x).const_mul 8)).add_const 16).neg)
      apply (hbase.congr_of_eventuallyEq ?_).congr_deriv
      · norm_num
        ring
      · filter_upwards with y
        simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    have hinner : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
      have hraw := (hasDerivAt_pow 2 x).neg.div_const 2
      apply hraw.congr_deriv
      ring
    have h := hpoly.mul hinner.exp
    apply h.congr_deriv
    ring
  have hi : IntegrableOn
      (fun x : ℝ => x ^ 3 * (x ^ 2 - 4) ^ 2 * Real.exp (-(x ^ 2) / 2))
      (Ioi a) := by
    have h7 := integrable_pow_mul_standardRadialDecay 7
    have h5 := (integrable_pow_mul_standardRadialDecay 5).const_mul 8
    have h3 := (integrable_pow_mul_standardRadialDecay 3).const_mul 16
    have hsum : Integrable
        (fun x : ℝ =>
          x ^ 7 * Real.exp (-(x ^ 2) / 2) -
            8 * (x ^ 5 * Real.exp (-(x ^ 2) / 2)) +
            16 * (x ^ 3 * Real.exp (-(x ^ 2) / 2))) :=
      (h7.sub h5).add h3
    apply (hsum.congr ?_).integrableOn
    filter_upwards with x
    ring
  have ht : Tendsto
      (fun y : ℝ =>
        -(y ^ 6 - 2 * y ^ 4 + 8 * y ^ 2 + 16) *
          Real.exp (-(y ^ 2) / 2)) atTop (𝓝 0) := by
    have h6 := (tendsto_pow_mul_standardRadialDecay_atTop_zero 6).neg
    have h4 :=
      (tendsto_pow_mul_standardRadialDecay_atTop_zero 4).const_mul 2
    have h2 :=
      (tendsto_pow_mul_standardRadialDecay_atTop_zero 2).const_mul (-8)
    have h0 :=
      (tendsto_pow_mul_standardRadialDecay_atTop_zero 0).const_mul (-16)
    have hsum := ((h6.add h4).add h2).add h0
    have heq :
        (fun y : ℝ =>
          -(y ^ 6 * Real.exp (-(y ^ 2) / 2)) +
              2 * (y ^ 4 * Real.exp (-(y ^ 2) / 2)) +
              -8 * (y ^ 2 * Real.exp (-(y ^ 2) / 2)) +
              -16 * (y ^ 0 * Real.exp (-(y ^ 2) / 2))) =ᶠ[atTop]
        (fun y : ℝ =>
          -(y ^ 6 - 2 * y ^ 4 + 8 * y ^ 2 + 16) *
            Real.exp (-(y ^ 2) / 2)) := by
      filter_upwards with y
      ring
    simpa using hsum.congr' heq
  convert integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi ht using 1
  ring

/-- Exact Euclidean-energy tail integral against the normalized planar
Gaussian density, before bundling the density into the measure. -/
theorem integral_radiusSquared_mul_density_openRadialTail
    (R : ℝ) (hR : 0 ≤ R) :
    ∫ z in openRadialTail R,
        radiusSquared z * standardGaussianDensityReal z =
      (R + 2) * Real.exp (-R / 2) := by
  have htail := measurableSet_openRadialTail R
  rw [← integral_indicator htail]
  rw [← integral_comp_polarCoord_symm]
  have htarget : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hprod : MeasurableSet (Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  calc
    (∫ p in polarCoord.target,
        p.1 • (openRadialTail R).indicator
          (fun z => radiusSquared z * standardGaussianDensityReal z)
          (polarCoord.symm p)) =
        ∫ p in (Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi),
          weightedPolarGaussianIntegrand p := by
      rw [← integral_indicator htarget, ← integral_indicator hprod]
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ polarCoord.target
      · have hp1 : 0 < p.1 := hp.1
        have hp2 : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
        have hrs : radiusSquared (polarCoord.symm p) = p.1 ^ 2 := by
          unfold radiusSquared
          simp [polarCoord_symm_apply]
          nlinarith [Real.sin_sq_add_cos_sq p.2]
        have hevent : R < radiusSquared (polarCoord.symm p) ↔ Real.sqrt R < p.1 := by
          rw [hrs, Real.sqrt_lt hR hp1.le]
        by_cases hb : Real.sqrt R < p.1
        · have hpB : p ∈ Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hb, hp2⟩
          simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hpB]
          rw [indicator_of_mem (show polarCoord.symm p ∈ openRadialTail R from hevent.mpr hb)]
          unfold standardGaussianDensityReal weightedPolarGaussianIntegrand
          rw [hrs]
          simp [smul_eq_mul]
          ring
        · have hpB : p ∉ Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := by
            intro h
            exact hb h.1
          have hnTail : polarCoord.symm p ∉ openRadialTail R := fun hh => hb (hevent.mp hh)
          rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hpB,
            Set.indicator_of_notMem hnTail]
          simp
      · have hpB : p ∉ Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := by
          intro hb
          apply hp
          exact ⟨lt_of_le_of_lt (Real.sqrt_nonneg R) hb.1, hb.2⟩
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpB]
    _ = (R + 2) * Real.exp (-R / 2) := by
      unfold weightedPolarGaussianIntegrand
      rw [show (fun p : ℝ × ℝ =>
          (2 * Real.pi)⁻¹ * p.1 ^ 3 * Real.exp (-(p.1 ^ 2) / 2)) =
        fun p => ((2 * Real.pi)⁻¹ * p.1 ^ 3 * Real.exp (-(p.1 ^ 2) / 2)) *
          (1 : ℝ) by funext p; ring]
      rw [Measure.volume_eq_prod, setIntegral_prod_mul
        (fun r : ℝ => (2 * Real.pi)⁻¹ * r ^ 3 * Real.exp (-(r ^ 2) / 2))
        (fun _ : ℝ => (1 : ℝ)) (Ioi (Real.sqrt R)) (Ioo (-Real.pi) Real.pi)]
      have hr : ∫ x : ℝ in Ioi (Real.sqrt R), x ^ 3 * Real.exp (-(x ^ 2) / 2) =
          (R + 2) * Real.exp (-R / 2) := by
        rw [radialGaussianThirdMoment_Ioi, Real.sq_sqrt hR]
      have hrnorm : ∫ x : ℝ in Ioi (Real.sqrt R),
          (2 * Real.pi)⁻¹ * x ^ 3 * Real.exp (-(x ^ 2) / 2) =
          (2 * Real.pi)⁻¹ * ((R + 2) * Real.exp (-R / 2)) := by
        rw [show (fun x : ℝ =>
            (2 * Real.pi)⁻¹ * x ^ 3 * Real.exp (-(x ^ 2) / 2)) =
          fun x => (2 * Real.pi)⁻¹ * (x ^ 3 * Real.exp (-(x ^ 2) / 2)) by
            funext x; ring]
        rw [integral_const_mul, hr]
      have htheta : ∫ _y : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ) =
          2 * Real.pi := by
        rw [integral_const]
        simp [Real.pi_pos.le]
        ring
      rw [hrnorm, htheta]
      field_simp [Real.pi_ne_zero]

/-- Exact third weighted radial tail moment against the planar Gaussian
density.  This is the Euclidean squared energy of the cubic infinitesimal
field, not yet a statement about the product norm. -/
theorem integral_cubicVelocityEnergy_mul_density_openRadialTail
    (R : ℝ) (hR : 0 ≤ R) :
    ∫ z in openRadialTail R,
        radiusSquared z * (radiusSquared z - 4) ^ 2 *
          standardGaussianDensityReal z =
      (R ^ 3 - 2 * R ^ 2 + 8 * R + 16) * Real.exp (-R / 2) := by
  have htail := measurableSet_openRadialTail R
  rw [← integral_indicator htail]
  rw [← integral_comp_polarCoord_symm]
  have htarget : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hprod : MeasurableSet (Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  calc
    (∫ p in polarCoord.target,
        p.1 • (openRadialTail R).indicator
          (fun z => radiusSquared z * (radiusSquared z - 4) ^ 2 *
            standardGaussianDensityReal z)
          (polarCoord.symm p)) =
        ∫ p in (Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi),
          cubicVelocityPolarGaussianIntegrand p := by
      rw [← integral_indicator htarget, ← integral_indicator hprod]
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ polarCoord.target
      · have hp1 : 0 < p.1 := hp.1
        have hp2 : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
        have hrs : radiusSquared (polarCoord.symm p) = p.1 ^ 2 := by
          unfold radiusSquared
          simp [polarCoord_symm_apply]
          nlinarith [Real.sin_sq_add_cos_sq p.2]
        have hevent : R < radiusSquared (polarCoord.symm p) ↔ Real.sqrt R < p.1 := by
          rw [hrs, Real.sqrt_lt hR hp1.le]
        by_cases hb : Real.sqrt R < p.1
        · have hpB : p ∈ Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hb, hp2⟩
          simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hpB]
          rw [indicator_of_mem (show polarCoord.symm p ∈ openRadialTail R from hevent.mpr hb)]
          unfold standardGaussianDensityReal cubicVelocityPolarGaussianIntegrand
          rw [hrs]
          simp [smul_eq_mul]
          ring
        · have hpB : p ∉ Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := by
            intro h
            exact hb h.1
          have hnTail : polarCoord.symm p ∉ openRadialTail R := fun hh => hb (hevent.mp hh)
          rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hpB,
            Set.indicator_of_notMem hnTail]
          simp
      · have hpB : p ∉ Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := by
          intro hb
          apply hp
          exact ⟨lt_of_le_of_lt (Real.sqrt_nonneg R) hb.1, hb.2⟩
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpB]
    _ = (R ^ 3 - 2 * R ^ 2 + 8 * R + 16) * Real.exp (-R / 2) := by
      unfold cubicVelocityPolarGaussianIntegrand
      rw [show (fun p : ℝ × ℝ =>
          (2 * Real.pi)⁻¹ * p.1 ^ 3 * (p.1 ^ 2 - 4) ^ 2 *
            Real.exp (-(p.1 ^ 2) / 2)) =
        fun p => ((2 * Real.pi)⁻¹ * p.1 ^ 3 * (p.1 ^ 2 - 4) ^ 2 *
          Real.exp (-(p.1 ^ 2) / 2)) * (1 : ℝ) by funext p; ring]
      rw [Measure.volume_eq_prod, setIntegral_prod_mul
        (fun r : ℝ => (2 * Real.pi)⁻¹ * r ^ 3 * (r ^ 2 - 4) ^ 2 *
          Real.exp (-(r ^ 2) / 2))
        (fun _ : ℝ => (1 : ℝ)) (Ioi (Real.sqrt R)) (Ioo (-Real.pi) Real.pi)]
      have hs2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR
      have hs4 : Real.sqrt R ^ 4 = R ^ 2 := by
        calc
          Real.sqrt R ^ 4 = (Real.sqrt R ^ 2) ^ 2 := by ring
          _ = R ^ 2 := by rw [hs2]
      have hs6 : Real.sqrt R ^ 6 = R ^ 3 := by
        calc
          Real.sqrt R ^ 6 = (Real.sqrt R ^ 2) ^ 3 := by ring
          _ = R ^ 3 := by rw [hs2]
      have hr : ∫ x : ℝ in Ioi (Real.sqrt R),
          x ^ 3 * (x ^ 2 - 4) ^ 2 * Real.exp (-(x ^ 2) / 2) =
          (R ^ 3 - 2 * R ^ 2 + 8 * R + 16) * Real.exp (-R / 2) := by
        rw [radialGaussianCubicVelocityMoment_Ioi, hs2, hs4, hs6]
      have hrnorm : ∫ x : ℝ in Ioi (Real.sqrt R),
          (2 * Real.pi)⁻¹ * x ^ 3 * (x ^ 2 - 4) ^ 2 *
            Real.exp (-(x ^ 2) / 2) =
          (2 * Real.pi)⁻¹ *
            ((R ^ 3 - 2 * R ^ 2 + 8 * R + 16) * Real.exp (-R / 2)) := by
        rw [show (fun x : ℝ =>
            (2 * Real.pi)⁻¹ * x ^ 3 * (x ^ 2 - 4) ^ 2 *
              Real.exp (-(x ^ 2) / 2)) =
          fun x => (2 * Real.pi)⁻¹ *
            (x ^ 3 * (x ^ 2 - 4) ^ 2 * Real.exp (-(x ^ 2) / 2)) by
              funext x; ring]
        rw [integral_const_mul, hr]
      have htheta : ∫ _y : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ) =
          2 * Real.pi := by
        rw [integral_const]
        simp [Real.pi_pos.le]
        ring
      rw [hrnorm, htheta]
      field_simp [Real.pi_ne_zero]

/-- The exact third weighted radial tail moment for the actual standard
Gaussian probability measure. -/
theorem integral_cubicVelocityEnergy_openRadialTail_standardGaussian
    (R : ℝ) (hR : 0 ≤ R) :
    ∫ z in openRadialTail R,
        radiusSquared z * (radiusSquared z - 4) ^ 2
          ∂standardGaussianMeasure =
      (R ^ 3 - 2 * R ^ 2 + 8 * R + 16) * Real.exp (-R / 2) := by
  rw [standardGaussianMeasure]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    standardGaussianDensity_measurable]
  · convert integral_cubicVelocityEnergy_mul_density_openRadialTail R hR using 1
    apply setIntegral_congr_fun (measurableSet_openRadialTail R)
    intro z _
    unfold standardGaussianDensity standardGaussianDensityReal
    change (ENNReal.ofReal
      ((2 * Real.pi)⁻¹ * Real.exp (-radiusSquared z / 2))).toReal •
        (radiusSquared z * (radiusSquared z - 4) ^ 2) =
      radiusSquared z * (radiusSquared z - 4) ^ 2 *
        ((2 * Real.pi)⁻¹ * Real.exp (-radiusSquared z / 2))
    rw [ENNReal.toReal_ofReal]
    · simp [smul_eq_mul]
      ring
    · positivity
  · filter_upwards with z
    exact ENNReal.ofReal_lt_top
  · exact measurableSet_openRadialTail R

/-- The same weighted tail identity for the actual standard Gaussian
probability measure. -/
theorem integral_radiusSquared_openRadialTail_standardGaussian
    (R : ℝ) (hR : 0 ≤ R) :
    ∫ z in openRadialTail R, radiusSquared z ∂standardGaussianMeasure =
      (R + 2) * Real.exp (-R / 2) := by
  rw [standardGaussianMeasure]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    standardGaussianDensity_measurable]
  · convert integral_radiusSquared_mul_density_openRadialTail R hR using 1
    apply setIntegral_congr_fun (measurableSet_openRadialTail R)
    intro z _
    unfold standardGaussianDensity standardGaussianDensityReal
    change (ENNReal.ofReal
      ((2 * Real.pi)⁻¹ * Real.exp (-radiusSquared z / 2))).toReal • radiusSquared z =
        radiusSquared z * ((2 * Real.pi)⁻¹ * Real.exp (-radiusSquared z / 2))
    rw [ENNReal.toReal_ofReal]
    · simp [smul_eq_mul]
      ring
    · positivity
  · filter_upwards with z
    exact ENNReal.ofReal_lt_top
  · exact measurableSet_openRadialTail R

/-- Euclidean displacement energy of any radial twist is at most four times
the input Euclidean energy. -/
theorem radiusSquared_radialTwist_sub_le_four
    (a : ℝ → ℝ) (z : ℝ × ℝ) :
    radiusSquared (radialTwist a z - z) ≤ 4 * radiusSquared z := by
  unfold radialTwist rotate radiusSquared
  dsimp
  have hcos := neg_one_le_cos (a (z.1 ^ 2 + z.2 ^ 2))
  nlinarith [Real.sin_sq_add_cos_sq (a (z.1 ^ 2 + z.2 ^ 2))]

/-- Product-max-norm displacement energy is controlled through the explicit
Euclidean bridge; no norm identification is used. -/
theorem productNormSq_affineRadialTwist_sub_le_four (κ : ℝ) (z : ℝ × ℝ) :
    ‖affineRadialTwist κ z - z‖ ^ 2 ≤ 4 * radiusSquared z := by
  exact (productNormSq_le_radiusSquared _).trans
    (radiusSquared_radialTwist_sub_le_four _ z)

/-- Product-max-norm energy of the genuine unit-amplitude infinitesimal
field is bounded by its Euclidean energy.  The right side is the cubic radial
weight whose exact Gaussian tail moment is proved above. -/
theorem productNormSq_velocity_one_le_cubicEnergy (z : ℝ × ℝ) :
    ‖velocity 1 z‖ ^ 2 ≤
      radiusSquared z * (radiusSquared z - 4) ^ 2 := by
  calc
    ‖velocity 1 z‖ ^ 2 ≤ radiusSquared (velocity 1 z) :=
      productNormSq_le_radiusSquared _
    _ = radiusSquared z * (radiusSquared z - 4) ^ 2 := by
      unfold velocity radialTwistInfinitesimal affineProfile radiusSquared
      simp
      ring

/-! ## Actual moving tail displacement -/

/-- The displacement on the open complement of the quantitative core. -/
def tailDisplacement (alpha kappa : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  (openRadialTail (4 + alpha / kappa)).indicator
    (fun z => affineRadialTwist kappa z - z)

theorem tailDisplacement_aestronglyMeasurable (alpha kappa : ℝ) :
    AEStronglyMeasurable (tailDisplacement alpha kappa) standardGaussianMeasure := by
  have hcontinuous : Continuous (fun z : ℝ × ℝ => affineRadialTwist kappa z - z) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hasFDerivAt_affineRadialTwist kappa z).continuousAt.sub continuousAt_id
  exact hcontinuous.aestronglyMeasurable.indicator
    (measurableSet_openRadialTail (4 + alpha / kappa))

private theorem integrable_radiusSquared_standardGaussian :
    Integrable radiusSquared standardGaussianMeasure := by
  have hnorm : Integrable (fun z : ℝ × ℝ => ‖z‖ ^ 2) standardGaussianMeasure :=
    (memLp_two_iff_integrable_sq_norm position_memLp_two.aestronglyMeasurable).mp
      position_memLp_two
  apply (hnorm.const_mul 2).mono'
  · unfold radiusSquared
    fun_prop
  · exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact radiusSquared_le_two_productNormSq z
      · unfold radiusSquared
        positivity

/-- The actual product-norm squared tail displacement is integrable. -/
theorem tailDisplacement_memLp_two (alpha kappa : ℝ) :
    MemLp (tailDisplacement alpha kappa) (2 : ℝ≥0∞) standardGaussianMeasure := by
  rw [memLp_two_iff_integrable_sq_norm
    (tailDisplacement_aestronglyMeasurable alpha kappa)]
  let B := openRadialTail (4 + alpha / kappa)
  have hB : MeasurableSet B := measurableSet_openRadialTail _
  have hmajorant : Integrable (B.indicator (fun z => 4 * radiusSquared z))
      standardGaussianMeasure :=
    (integrable_radiusSquared_standardGaussian.const_mul 4).integrableOn.integrable_indicator hB
  apply hmajorant.mono'
  · exact ((tailDisplacement_aestronglyMeasurable alpha kappa).norm.pow 2)
  · exact Filter.Eventually.of_forall fun z => by
      change ‖‖tailDisplacement alpha kappa z‖ ^ 2‖ ≤
        B.indicator (fun w => 4 * radiusSquared w) z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hz : z ∈ B
      · simp only [tailDisplacement, B, Set.indicator_of_mem hz]
        exact productNormSq_affineRadialTwist_sub_le_four kappa z
      · simp [tailDisplacement, B, hz]

/-- Exact scalar upper bound for the squared `L²` tail displacement. -/
theorem integral_sq_norm_tailDisplacement_le
    {alpha kappa : ℝ} (halpha : 0 < alpha) (hkappa : 0 < kappa) :
    ∫ z, ‖tailDisplacement alpha kappa z‖ ^ 2 ∂standardGaussianMeasure ≤
      4 * ((4 + alpha / kappa) + 2) *
        Real.exp (-(4 + alpha / kappa) / 2) := by
  let R := 4 + alpha / kappa
  let B := openRadialTail R
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : MeasurableSet B := measurableSet_openRadialTail R
  have hmajorant : Integrable (B.indicator (fun z => 4 * radiusSquared z))
      standardGaussianMeasure :=
    (integrable_radiusSquared_standardGaussian.const_mul 4).integrableOn.integrable_indicator hB
  have htailint : Integrable (fun z => ‖tailDisplacement alpha kappa z‖ ^ 2)
      standardGaussianMeasure :=
    (memLp_two_iff_integrable_sq_norm
      (tailDisplacement_aestronglyMeasurable alpha kappa)).mp
        (tailDisplacement_memLp_two alpha kappa)
  calc
    ∫ z, ‖tailDisplacement alpha kappa z‖ ^ 2 ∂standardGaussianMeasure ≤
        ∫ z, B.indicator (fun w => 4 * radiusSquared w) z
          ∂standardGaussianMeasure := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun z => sq_nonneg _
      · exact hmajorant
      · exact Filter.Eventually.of_forall fun z => by
          by_cases hz : z ∈ B
          · have hztail : z ∈ openRadialTail (4 + alpha / kappa) := by
              simpa [B, R] using hz
            simp only [tailDisplacement, Set.indicator_of_mem hztail,
              Set.indicator_of_mem hz]
            exact productNormSq_affineRadialTwist_sub_le_four kappa z
          · have hnTail : z ∉ openRadialTail (4 + alpha / kappa) := by
              simpa [B, R] using hz
            simp [tailDisplacement, hnTail, hz]
    _ = 4 * ∫ z in B, radiusSquared z ∂standardGaussianMeasure := by
      rw [integral_indicator hB, integral_const_mul]
    _ = 4 * (R + 2) * Real.exp (-R / 2) := by
      rw [integral_radiusSquared_openRadialTail_standardGaussian R hR]
      ring
    _ = 4 * ((4 + alpha / kappa) + 2) *
        Real.exp (-(4 + alpha / kappa) / 2) := by rfl

/-- The explicit scalar majorant for the squared tail `L²` energy. -/
def tailEnergyUpper (alpha kappa : ℝ) : ℝ :=
  4 * ((4 + alpha / kappa) + 2) *
    Real.exp (-(4 + alpha / kappa) / 2)

/-- The polynomially weighted Gaussian tail majorant is beyond every
algebraic order on the positive side. -/
theorem tailEnergyUpper_isLittleO_power_nhdsGT_zero
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    tailEnergyUpper alpha =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hN := VPSP.CausticGaussianTail.tendsto_normalizedTail_nhdsGT_zero
      (a := alpha / 2) (by positivity) N
    have hN1 := VPSP.CausticGaussianTail.tendsto_normalizedTail_nhdsGT_zero
      (a := alpha / 2) (by positivity) (N + 1)
    have hsum := (hN.const_mul 6).add (hN1.const_mul alpha)
    have hscaled := hsum.const_mul (4 * Real.exp (-2))
    have hscaled0 : Tendsto
        (fun kappa => 4 * Real.exp (-2) *
          (6 * VPSP.CausticGaussianTail.normalizedTail (alpha / 2) N kappa +
            alpha * VPSP.CausticGaussianTail.normalizedTail (alpha / 2) (N + 1) kappa))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hscaled
    apply hscaled0.congr'
    filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hk0 : kappa ≠ 0 := ne_of_gt hkappa
    simp only [VPSP.CausticGaussianTail.normalizedTail,
      tailEnergyUpper]
    rw [show -(4 + alpha / kappa) / 2 = -2 + (-(alpha / 2) / kappa) by
      field_simp [hk0]; ring]
    rw [Real.exp_add]
    field_simp [hk0, pow_succ]
    ring
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-- The genuine squared `L²` energy of the moving radial-twist tail is itself
beyond every algebraic order.  This is an amplitude result only. -/
theorem integral_sq_norm_tailDisplacement_isLittleO_power_nhdsGT_zero
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    (fun kappa : ℝ =>
      ∫ z, ‖tailDisplacement alpha kappa z‖ ^ 2 ∂standardGaussianMeasure)
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hupper :=
      (tailEnergyUpper_isLittleO_power_nhdsGT_zero halpha N).tendsto_div_nhds_zero
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (pow_nonneg hkappa.le _)
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      exact div_le_div_of_nonneg_right
        (integral_sq_norm_tailDisplacement_le halpha hkpos)
        (pow_nonneg hkpos.le _)
    · exact hupper
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-! ## Conditional tail-displacement specialization -/

/-- The generic conditional contraction applied to the actual moving
radial-twist tail displacement. -/
theorem condExp_tailDisplacement_lpNorm_two_le
    (m : MeasurableSpace (ℝ × ℝ)) (alpha kappa : ℝ) :
    lpNorm
        standardGaussianMeasure[tailDisplacement alpha kappa | m]
        (2 : ℝ≥0∞) standardGaussianMeasure ≤
      lpNorm (tailDisplacement alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure := by
  exact
    VPSP.ConditionalExpectationTailContraction.condExp_tail_lpNorm_two_le
      (tailDisplacement alpha kappa) (tailDisplacement_memLp_two alpha kappa)

/-- For this concrete tail, the square of the raw `lpNorm` is exactly the
integral of the product-norm square. -/
theorem sq_lpNorm_tailDisplacement_eq_integral (alpha kappa : ℝ) :
    lpNorm (tailDisplacement alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure ^ 2 =
      ∫ z, ‖tailDisplacement alpha kappa z‖ ^ 2 ∂standardGaussianMeasure := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (tailDisplacement_aestronglyMeasurable alpha kappa)]
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  have hintegral :
      (∫ z, ‖tailDisplacement alpha kappa z‖ ^ (2 : ℝ)
          ∂standardGaussianMeasure) =
        ∫ z, ‖tailDisplacement alpha kappa z‖ ^ 2
          ∂standardGaussianMeasure := by
    apply integral_congr_ae
    filter_upwards with z
    exact Real.rpow_two _
  rw [hintegral]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- Conditional tail-displacement energy inherits the explicit radial Gaussian
majorant.  This controls magnitude but contains no derivative or flow claim. -/
theorem sq_lpNorm_condExp_tailDisplacement_le_tailEnergyUpper
    (m : MeasurableSpace (ℝ × ℝ))
    {alpha kappa : ℝ} (halpha : 0 < alpha) (hkappa : 0 < kappa) :
    lpNorm
        standardGaussianMeasure[tailDisplacement alpha kappa | m]
        (2 : ℝ≥0∞) standardGaussianMeasure ^ 2 ≤
      tailEnergyUpper alpha kappa := by
  have hcontract := condExp_tailDisplacement_lpNorm_two_le m alpha kappa
  have hcond_nonneg : 0 ≤ lpNorm
      standardGaussianMeasure[tailDisplacement alpha kappa | m]
      (2 : ℝ≥0∞) standardGaussianMeasure := lpNorm_nonneg
  have htail_nonneg : 0 ≤ lpNorm (tailDisplacement alpha kappa)
      (2 : ℝ≥0∞) standardGaussianMeasure := lpNorm_nonneg
  calc
    lpNorm standardGaussianMeasure[tailDisplacement alpha kappa | m]
        (2 : ℝ≥0∞) standardGaussianMeasure ^ 2 ≤
        lpNorm (tailDisplacement alpha kappa) (2 : ℝ≥0∞)
          standardGaussianMeasure ^ 2 := by nlinarith
    _ = ∫ z, ‖tailDisplacement alpha kappa z‖ ^ 2
        ∂standardGaussianMeasure :=
      sq_lpNorm_tailDisplacement_eq_integral alpha kappa
    _ ≤ tailEnergyUpper alpha kappa :=
      integral_sq_norm_tailDisplacement_le halpha hkappa

/-- The conditional tail displacement's squared `L²` magnitude is beyond every
algebraic order.  This is the concrete LC3 conclusion available without any
spatial regularity assumption. -/
theorem sq_lpNorm_condExp_tailDisplacement_isLittleO_power_nhdsGT_zero
    (m : MeasurableSpace (ℝ × ℝ))
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    (fun kappa : ℝ =>
      lpNorm standardGaussianMeasure[tailDisplacement alpha kappa | m]
        (2 : ℝ≥0∞) standardGaussianMeasure ^ 2)
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hupper :=
      (tailEnergyUpper_isLittleO_power_nhdsGT_zero halpha N).tendsto_div_nhds_zero
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      exact div_nonneg (sq_nonneg _) (pow_nonneg hkpos.le _)
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      exact div_le_div_of_nonneg_right
        (sq_lpNorm_condExp_tailDisplacement_le_tailEnergyUpper m halpha hkpos)
        (pow_nonneg hkpos.le _)
    · exact hupper
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-- Consequently the conditional tail-displacement `L²` norm itself is beyond
every algebraic order. -/
theorem lpNorm_condExp_tailDisplacement_isLittleO_power_nhdsGT_zero
    (m : MeasurableSpace (ℝ × ℝ))
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    (fun kappa : ℝ =>
      lpNorm standardGaussianMeasure[tailDisplacement alpha kappa | m]
        (2 : ℝ≥0∞) standardGaussianMeasure)
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hsq :=
      (sq_lpNorm_condExp_tailDisplacement_isLittleO_power_nhdsGT_zero
        m halpha (2 * N)).tendsto_div_nhds_zero
    have hsqrt := Real.continuous_sqrt.tendsto 0
    have hcomp := hsqrt.comp hsq
    have hcomp0 : Tendsto
        ((fun x : ℝ => Real.sqrt x) ∘ fun kappa : ℝ =>
          lpNorm standardGaussianMeasure[tailDisplacement alpha kappa | m]
              (2 : ℝ≥0∞) standardGaussianMeasure ^ 2 /
            kappa ^ (2 * N))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hcomp
    apply hcomp0.congr'
    filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    change Real.sqrt
        (lpNorm standardGaussianMeasure[tailDisplacement alpha kappa | m]
            (2 : ℝ≥0∞) standardGaussianMeasure ^ 2 / kappa ^ (2 * N)) =
      lpNorm standardGaussianMeasure[tailDisplacement alpha kappa | m]
          (2 : ℝ≥0∞) standardGaussianMeasure / kappa ^ N
    rw [show kappa ^ (2 * N) = (kappa ^ N) ^ 2 by
      rw [show 2 * N = N + N by omega, pow_add, pow_two]]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (lpNorm_nonneg),
      Real.sqrt_sq (pow_nonneg hkpos.le N)]
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-! ## Normalized radial secant on the moving tail

`tailDisplacement` is not a velocity: it still contains one power of the
perturbation amplitude.  The following is the actual velocity-scale secant.
The definition is made for every real `kappa`; all asymptotic statements are
on `nhdsGT 0`, where inverse and norm scaling are unambiguous.
-/

/-- The actual normalized radial secant, restricted to the moving tail. -/
def normalizedTailSecant (alpha kappa : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  kappa⁻¹ • tailDisplacement alpha kappa

theorem normalizedTailSecant_memLp_two (alpha kappa : ℝ) :
    MemLp (normalizedTailSecant alpha kappa) (2 : ℝ≥0∞)
      standardGaussianMeasure := by
  exact (tailDisplacement_memLp_two alpha kappa).const_smul kappa⁻¹

/-- Exact `L²` norm scaling before restricting to positive amplitudes. -/
theorem lpNorm_normalizedTailSecant_eq_norm_inv_mul
    (alpha kappa : ℝ) :
    lpNorm (normalizedTailSecant alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure =
      ‖kappa⁻¹‖ * lpNorm (tailDisplacement alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure := by
  exact lpNorm_const_smul kappa⁻¹ (tailDisplacement alpha kappa)
    standardGaussianMeasure

/-- On the positive side, the normalized tail secant has precisely the
expected factor `kappa⁻¹`. -/
theorem lpNorm_normalizedTailSecant_eq_inv_mul
    (alpha : ℝ) {kappa : ℝ} (hkappa : 0 < kappa) :
    lpNorm (normalizedTailSecant alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure =
      kappa⁻¹ * lpNorm (tailDisplacement alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure := by
  rw [lpNorm_normalizedTailSecant_eq_norm_inv_mul]
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos hkappa]

/-- The raw tail-displacement norm, not merely its square, is beyond every
algebraic order. -/
theorem lpNorm_tailDisplacement_isLittleO_power_nhdsGT_zero
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    (fun kappa : ℝ =>
      lpNorm (tailDisplacement alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure)
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hsq :=
      (integral_sq_norm_tailDisplacement_isLittleO_power_nhdsGT_zero
        halpha (2 * N)).tendsto_div_nhds_zero
    have hsqrt := Real.continuous_sqrt.tendsto 0
    have hcomp := hsqrt.comp hsq
    have hcomp0 : Tendsto
        ((fun x : ℝ => Real.sqrt x) ∘ fun kappa : ℝ =>
          (∫ z, ‖tailDisplacement alpha kappa z‖ ^ 2
              ∂standardGaussianMeasure) /
            kappa ^ (2 * N))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hcomp
    apply hcomp0.congr'
    filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    change Real.sqrt
        ((∫ z, ‖tailDisplacement alpha kappa z‖ ^ 2
            ∂standardGaussianMeasure) / kappa ^ (2 * N)) =
      lpNorm (tailDisplacement alpha kappa) (2 : ℝ≥0∞)
          standardGaussianMeasure / kappa ^ N
    rw [← sq_lpNorm_tailDisplacement_eq_integral]
    rw [show kappa ^ (2 * N) = (kappa ^ N) ^ 2 by
      rw [show 2 * N = N + N by omega, pow_add, pow_two]]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (lpNorm_nonneg),
      Real.sqrt_sq (pow_nonneg hkpos.le N)]
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-- Division by the perturbation amplitude does not destroy the
beyond-all-orders tail estimate: the genuine radial secant is still smaller
than every prescribed algebraic power in raw `L²`. -/
theorem lpNorm_normalizedTailSecant_isLittleO_power_nhdsGT_zero
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    (fun kappa : ℝ =>
      lpNorm (normalizedTailSecant alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure)
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hnext :=
      (lpNorm_tailDisplacement_isLittleO_power_nhdsGT_zero halpha (N + 1)).tendsto_div_nhds_zero
    apply hnext.congr'
    filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    have hk0 : kappa ≠ 0 := ne_of_gt hkpos
    rw [lpNorm_normalizedTailSecant_eq_inv_mul alpha hkpos]
    rw [pow_succ]
    field_simp [hk0]
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-- Conditional expectation contracts the actual normalized tail secant, not
only the unnormalized displacement. -/
theorem condExp_normalizedTailSecant_lpNorm_two_le
    (m : MeasurableSpace (ℝ × ℝ)) (alpha kappa : ℝ) :
    lpNorm
        standardGaussianMeasure[normalizedTailSecant alpha kappa | m]
        (2 : ℝ≥0∞) standardGaussianMeasure ≤
      lpNorm (normalizedTailSecant alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure := by
  exact
    VPSP.ConditionalExpectationTailContraction.condExp_tail_lpNorm_two_le
      (normalizedTailSecant alpha kappa)
      (normalizedTailSecant_memLp_two alpha kappa)

/-- The conditionally expected normalized tail secant also remains beyond
every algebraic order in `L²`.  This is the velocity-scale LC3 estimate. -/
theorem lpNorm_condExp_normalizedTailSecant_isLittleO_power_nhdsGT_zero
    (m : MeasurableSpace (ℝ × ℝ))
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    (fun kappa : ℝ =>
      lpNorm standardGaussianMeasure[normalizedTailSecant alpha kappa | m]
        (2 : ℝ≥0∞) standardGaussianMeasure)
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hraw :=
      (lpNorm_normalizedTailSecant_isLittleO_power_nhdsGT_zero halpha N).tendsto_div_nhds_zero
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      exact div_nonneg lpNorm_nonneg (pow_nonneg hkpos.le _)
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      exact div_le_div_of_nonneg_right
        (condExp_normalizedTailSecant_lpNorm_two_le m alpha kappa)
        (pow_nonneg hkpos.le _)
    · exact hraw
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-- Before applying the moving-tail indicator, the normalized radial secant
converges pointwise to the genuine infinitesimal field `velocity 1`. -/
theorem affineRadialTwist_secant_tendsto_velocity_one (z : ℝ × ℝ) :
    Tendsto
      (fun kappa : ℝ =>
        kappa⁻¹ • (affineRadialTwist kappa z - z))
      (𝓝[>] (0 : ℝ)) (𝓝 (velocity 1 z)) := by
  have hzero : affineRadialTwist 0 z = z := by
    unfold affineRadialTwist
    rw [show affineProfile 0 = (fun _ : ℝ => 0) by
      funext r
      simp [affineProfile]]
    exact radialTwist_zero z
  have hfun :
      (fun kappa : ℝ => kappa⁻¹ • (flow 1 kappa z - flow 1 0 z)) =
        fun kappa : ℝ =>
          kappa⁻¹ • (affineRadialTwist kappa z - z) := by
    funext kappa
    simp only [flow, mul_one, hzero]
  rw [← hfun]
  exact flow_secant_tendsto_velocity 1 z

/-! ## Moving-tail infinitesimal field and strong `L²` identification -/

/-- The genuine infinitesimal radial field, restricted by exactly the same
moving-tail indicator as the normalized secant. -/
def tailInfinitesimalVelocity (alpha kappa : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  (openRadialTail (4 + alpha / kappa)).indicator (velocity 1)

theorem tailInfinitesimalVelocity_aestronglyMeasurable (alpha kappa : ℝ) :
    AEStronglyMeasurable (tailInfinitesimalVelocity alpha kappa)
      standardGaussianMeasure := by
  have hcontinuous : Continuous (velocity 1) := by
    unfold velocity radialTwistInfinitesimal affineProfile radiusSquared
    fun_prop
  exact hcontinuous.aestronglyMeasurable.indicator
    (measurableSet_openRadialTail (4 + alpha / kappa))

theorem tailInfinitesimalVelocity_memLp_two (alpha kappa : ℝ) :
    MemLp (tailInfinitesimalVelocity alpha kappa) (2 : ℝ≥0∞)
      standardGaussianMeasure := by
  exact (velocity_memLp_two 1).indicator
    (measurableSet_openRadialTail (4 + alpha / kappa))

private theorem integrable_cubicVelocityEnergy_standardGaussian :
    Integrable
      (fun z : ℝ × ℝ =>
        radiusSquared z * (radiusSquared z - 4) ^ 2)
      standardGaussianMeasure := by
  have hv : Integrable (fun z : ℝ × ℝ => ‖velocity 1 z‖ ^ 2)
      standardGaussianMeasure :=
    (memLp_two_iff_integrable_sq_norm
      (velocity_memLp_two 1).aestronglyMeasurable).mp (velocity_memLp_two 1)
  apply (hv.const_mul 2).mono'
  · unfold radiusSquared
    fun_prop
  · exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · calc
          radiusSquared z * (radiusSquared z - 4) ^ 2 =
              radiusSquared (velocity 1 z) := by
                unfold velocity radialTwistInfinitesimal affineProfile radiusSquared
                simp
                ring
          _ ≤ 2 * ‖velocity 1 z‖ ^ 2 := radiusSquared_le_two_productNormSq _
      · exact mul_nonneg (by unfold radiusSquared; positivity) (sq_nonneg _)

/-- Exact polynomial-exponential majorant for the truncated infinitesimal
field's squared product-norm energy. -/
def tailInfinitesimalEnergyUpper (alpha kappa : ℝ) : ℝ :=
  let R := 4 + alpha / kappa
  (R ^ 3 - 2 * R ^ 2 + 8 * R + 16) * Real.exp (-R / 2)

theorem integral_sq_norm_tailInfinitesimalVelocity_le
    {alpha kappa : ℝ} (halpha : 0 < alpha) (hkappa : 0 < kappa) :
    ∫ z, ‖tailInfinitesimalVelocity alpha kappa z‖ ^ 2
        ∂standardGaussianMeasure ≤
      tailInfinitesimalEnergyUpper alpha kappa := by
  let R := 4 + alpha / kappa
  let B := openRadialTail R
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : MeasurableSet B := measurableSet_openRadialTail R
  have hmajorant : Integrable
      (B.indicator (fun z => radiusSquared z * (radiusSquared z - 4) ^ 2))
      standardGaussianMeasure :=
    integrable_cubicVelocityEnergy_standardGaussian.integrableOn.integrable_indicator hB
  calc
    ∫ z, ‖tailInfinitesimalVelocity alpha kappa z‖ ^ 2
        ∂standardGaussianMeasure ≤
        ∫ z, B.indicator
          (fun w => radiusSquared w * (radiusSquared w - 4) ^ 2) z
          ∂standardGaussianMeasure := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun z => sq_nonneg _
      · exact hmajorant
      · exact Filter.Eventually.of_forall fun z => by
          by_cases hz : z ∈ B
          · have hztail : z ∈ openRadialTail (4 + alpha / kappa) := by
              simpa [B, R] using hz
            simp only [tailInfinitesimalVelocity, Set.indicator_of_mem hztail,
              Set.indicator_of_mem hz]
            exact productNormSq_velocity_one_le_cubicEnergy z
          · have hnTail : z ∉ openRadialTail (4 + alpha / kappa) := by
              simpa [B, R] using hz
            simp [tailInfinitesimalVelocity, hnTail, hz]
    _ = ∫ z in B, radiusSquared z * (radiusSquared z - 4) ^ 2
          ∂standardGaussianMeasure := by rw [integral_indicator hB]
    _ = (R ^ 3 - 2 * R ^ 2 + 8 * R + 16) * Real.exp (-R / 2) :=
      integral_cubicVelocityEnergy_openRadialTail_standardGaussian R hR
    _ = tailInfinitesimalEnergyUpper alpha kappa := by rfl

/-- The exact third-moment majorant is still beyond every algebraic order as
the positive perturbation amplitude tends to zero. -/
theorem tailInfinitesimalEnergyUpper_isLittleO_power_nhdsGT_zero
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    tailInfinitesimalEnergyUpper alpha
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hN := VPSP.CausticGaussianTail.tendsto_normalizedTail_nhdsGT_zero
      (a := alpha / 2) (by positivity) N
    have hN1 := VPSP.CausticGaussianTail.tendsto_normalizedTail_nhdsGT_zero
      (a := alpha / 2) (by positivity) (N + 1)
    have hN2 := VPSP.CausticGaussianTail.tendsto_normalizedTail_nhdsGT_zero
      (a := alpha / 2) (by positivity) (N + 2)
    have hN3 := VPSP.CausticGaussianTail.tendsto_normalizedTail_nhdsGT_zero
      (a := alpha / 2) (by positivity) (N + 3)
    have hsum := (((hN.const_mul 80).add (hN1.const_mul (40 * alpha))).add
      (hN2.const_mul (10 * alpha ^ 2))).add (hN3.const_mul (alpha ^ 3))
    have hscaled := hsum.const_mul (Real.exp (-2))
    have hscaled0 : Tendsto
        (fun kappa => Real.exp (-2) *
          (80 * VPSP.CausticGaussianTail.normalizedTail (alpha / 2) N kappa +
            40 * alpha * VPSP.CausticGaussianTail.normalizedTail
              (alpha / 2) (N + 1) kappa +
            10 * alpha ^ 2 * VPSP.CausticGaussianTail.normalizedTail
              (alpha / 2) (N + 2) kappa +
            alpha ^ 3 * VPSP.CausticGaussianTail.normalizedTail
              (alpha / 2) (N + 3) kappa))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [mul_assoc] using hscaled
    apply hscaled0.congr'
    filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hk0 : kappa ≠ 0 := ne_of_gt hkappa
    simp only [VPSP.CausticGaussianTail.normalizedTail,
      tailInfinitesimalEnergyUpper]
    rw [show -(4 + alpha / kappa) / 2 = -2 + (-(alpha / 2) / kappa) by
      field_simp [hk0]; ring]
    rw [Real.exp_add]
    field_simp [hk0, pow_succ]
    ring
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-- Exact conversion of the truncated infinitesimal field's `lpNorm²` to its
squared product-norm integral. -/
theorem sq_lpNorm_tailInfinitesimalVelocity_eq_integral (alpha kappa : ℝ) :
    lpNorm (tailInfinitesimalVelocity alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure ^ 2 =
      ∫ z, ‖tailInfinitesimalVelocity alpha kappa z‖ ^ 2
        ∂standardGaussianMeasure := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (tailInfinitesimalVelocity_aestronglyMeasurable alpha kappa)]
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  have hintegral :
      (∫ z, ‖tailInfinitesimalVelocity alpha kappa z‖ ^ (2 : ℝ)
          ∂standardGaussianMeasure) =
        ∫ z, ‖tailInfinitesimalVelocity alpha kappa z‖ ^ 2
          ∂standardGaussianMeasure := by
    apply integral_congr_ae
    filter_upwards with z
    exact Real.rpow_two _
  rw [hintegral, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem sq_lpNorm_tailInfinitesimalVelocity_isLittleO_power_nhdsGT_zero
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    (fun kappa : ℝ =>
      lpNorm (tailInfinitesimalVelocity alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure ^ 2)
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hupper :=
      (tailInfinitesimalEnergyUpper_isLittleO_power_nhdsGT_zero
        halpha N).tendsto_div_nhds_zero
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      exact div_nonneg (sq_nonneg _) (pow_nonneg hkpos.le _)
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      have hsq :
          lpNorm (tailInfinitesimalVelocity alpha kappa) (2 : ℝ≥0∞)
              standardGaussianMeasure ^ 2 ≤
            tailInfinitesimalEnergyUpper alpha kappa := by
        rw [sq_lpNorm_tailInfinitesimalVelocity_eq_integral]
        exact integral_sq_norm_tailInfinitesimalVelocity_le halpha hkpos
      exact div_le_div_of_nonneg_right hsq (pow_nonneg hkpos.le _)
    · exact hupper
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-- The truncated genuine infinitesimal field itself has beyond-all-orders
`L²` norm on the moving Gaussian tail. -/
theorem lpNorm_tailInfinitesimalVelocity_isLittleO_power_nhdsGT_zero
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    (fun kappa : ℝ =>
      lpNorm (tailInfinitesimalVelocity alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure)
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hsq :=
      (sq_lpNorm_tailInfinitesimalVelocity_isLittleO_power_nhdsGT_zero
        halpha (2 * N)).tendsto_div_nhds_zero
    have hcomp := Real.continuous_sqrt.tendsto 0 |>.comp hsq
    have hcomp0 : Tendsto
        ((fun x : ℝ => Real.sqrt x) ∘ fun kappa : ℝ =>
          lpNorm (tailInfinitesimalVelocity alpha kappa) (2 : ℝ≥0∞)
              standardGaussianMeasure ^ 2 / kappa ^ (2 * N))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hcomp
    apply hcomp0.congr'
    filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    change Real.sqrt
        (lpNorm (tailInfinitesimalVelocity alpha kappa) (2 : ℝ≥0∞)
            standardGaussianMeasure ^ 2 / kappa ^ (2 * N)) =
      lpNorm (tailInfinitesimalVelocity alpha kappa) (2 : ℝ≥0∞)
          standardGaussianMeasure / kappa ^ N
    rw [show kappa ^ (2 * N) = (kappa ^ N) ^ 2 by
      rw [show 2 * N = N + N by omega, pow_add, pow_two]]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq lpNorm_nonneg,
      Real.sqrt_sq (pow_nonneg hkpos.le N)]
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-- Strong `L²` error between the normalized moving-tail secant and the
correspondingly truncated genuine radial infinitesimal field. -/
def movingTailSecantError (alpha kappa : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  normalizedTailSecant alpha kappa - tailInfinitesimalVelocity alpha kappa

theorem movingTailSecantError_memLp_two (alpha kappa : ℝ) :
    MemLp (movingTailSecantError alpha kappa) (2 : ℝ≥0∞)
      standardGaussianMeasure :=
  (normalizedTailSecant_memLp_two alpha kappa).sub
    (tailInfinitesimalVelocity_memLp_two alpha kappa)

theorem lpNorm_movingTailSecantError_isLittleO_power_nhdsGT_zero
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    (fun kappa : ℝ =>
      lpNorm (movingTailSecantError alpha kappa) (2 : ℝ≥0∞)
        standardGaussianMeasure)
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hsec :=
      (lpNorm_normalizedTailSecant_isLittleO_power_nhdsGT_zero
        halpha N).tendsto_div_nhds_zero
    have hinf :=
      (lpNorm_tailInfinitesimalVelocity_isLittleO_power_nhdsGT_zero
        halpha N).tendsto_div_nhds_zero
    have hupper := hsec.add hinf
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      exact div_nonneg lpNorm_nonneg (pow_nonneg hkpos.le _)
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      have hbound :
          lpNorm (movingTailSecantError alpha kappa) (2 : ℝ≥0∞)
              standardGaussianMeasure ≤
            lpNorm (normalizedTailSecant alpha kappa) (2 : ℝ≥0∞)
                standardGaussianMeasure +
              lpNorm (tailInfinitesimalVelocity alpha kappa) (2 : ℝ≥0∞)
                standardGaussianMeasure := by
        exact lpNorm_sub_le
          (normalizedTailSecant_memLp_two alpha kappa) (by norm_num)
      exact div_le_div_of_nonneg_right hbound (pow_nonneg hkpos.le _)
    · simpa [add_div] using hupper
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-- Conditional expectation preserves the strong moving-tail error estimate
by `L²` contraction. -/
theorem lpNorm_condExp_movingTailSecantError_isLittleO_power_nhdsGT_zero
    (m : MeasurableSpace (ℝ × ℝ))
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    (fun kappa : ℝ =>
      lpNorm standardGaussianMeasure[movingTailSecantError alpha kappa | m]
        (2 : ℝ≥0∞) standardGaussianMeasure)
      =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · have hraw :=
      (lpNorm_movingTailSecantError_isLittleO_power_nhdsGT_zero
        halpha N).tendsto_div_nhds_zero
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      exact div_nonneg lpNorm_nonneg (pow_nonneg hkpos.le _)
    · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
      have hkpos : 0 < kappa := by simpa using hkappa
      have hbound :
          lpNorm standardGaussianMeasure[movingTailSecantError alpha kappa | m]
              (2 : ℝ≥0∞) standardGaussianMeasure ≤
            lpNorm (movingTailSecantError alpha kappa) (2 : ℝ≥0∞)
              standardGaussianMeasure := by
        exact
          VPSP.ConditionalExpectationTailContraction.condExp_tail_lpNorm_two_le
            (movingTailSecantError alpha kappa)
            (movingTailSecantError_memLp_two alpha kappa)
      exact div_le_div_of_nonneg_right hbound (pow_nonneg hkpos.le _)
    · exact hraw
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    have hkpos : 0 < kappa := by simpa using hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkpos) hzero).elim

/-!
This closes the previously named third-weighted-moment boundary for the
explicit radial family: the normalized secant and its matching truncated
infinitesimal field differ by `o(kappa^N)` in raw and conditional `L²` for
every `N`. It does **not** identify either object with the nonlinear
rectification velocity and provides no spatial derivative or ODE/RLF claim.
-/

end

end VPSP.RadialTwistTailVelocity

#print axioms VPSP.RadialTwistTailVelocity.radialGaussianThirdMoment_Ioi
#print axioms VPSP.RadialTwistTailVelocity.integral_radiusSquared_openRadialTail_standardGaussian
#print axioms VPSP.RadialTwistTailVelocity.radiusSquared_radialTwist_sub_le_four
#print axioms VPSP.RadialTwistTailVelocity.productNormSq_affineRadialTwist_sub_le_four
#print axioms VPSP.RadialTwistTailVelocity.tailDisplacement_memLp_two
#print axioms VPSP.RadialTwistTailVelocity.integral_sq_norm_tailDisplacement_le
#print axioms VPSP.RadialTwistTailVelocity.integral_sq_norm_tailDisplacement_isLittleO_power_nhdsGT_zero
#print axioms VPSP.RadialTwistTailVelocity.condExp_tailDisplacement_lpNorm_two_le
#print axioms VPSP.RadialTwistTailVelocity.sq_lpNorm_condExp_tailDisplacement_le_tailEnergyUpper
#print axioms VPSP.RadialTwistTailVelocity.lpNorm_condExp_tailDisplacement_isLittleO_power_nhdsGT_zero
#print axioms VPSP.RadialTwistTailVelocity.lpNorm_normalizedTailSecant_eq_inv_mul
#print axioms VPSP.RadialTwistTailVelocity.lpNorm_tailDisplacement_isLittleO_power_nhdsGT_zero
#print axioms VPSP.RadialTwistTailVelocity.lpNorm_normalizedTailSecant_isLittleO_power_nhdsGT_zero
#print axioms VPSP.RadialTwistTailVelocity.condExp_normalizedTailSecant_lpNorm_two_le
#print axioms VPSP.RadialTwistTailVelocity.lpNorm_condExp_normalizedTailSecant_isLittleO_power_nhdsGT_zero
#print axioms VPSP.RadialTwistTailVelocity.affineRadialTwist_secant_tendsto_velocity_one
#print axioms VPSP.RadialTwistTailVelocity.radialGaussianCubicVelocityMoment_Ioi
#print axioms VPSP.RadialTwistTailVelocity.integral_cubicVelocityEnergy_openRadialTail_standardGaussian
#print axioms VPSP.RadialTwistTailVelocity.productNormSq_velocity_one_le_cubicEnergy
#print axioms VPSP.RadialTwistTailVelocity.tailInfinitesimalEnergyUpper_isLittleO_power_nhdsGT_zero
#print axioms VPSP.RadialTwistTailVelocity.lpNorm_tailInfinitesimalVelocity_isLittleO_power_nhdsGT_zero
#print axioms VPSP.RadialTwistTailVelocity.lpNorm_movingTailSecantError_isLittleO_power_nhdsGT_zero
#print axioms VPSP.RadialTwistTailVelocity.lpNorm_condExp_movingTailSecantError_isLittleO_power_nhdsGT_zero
