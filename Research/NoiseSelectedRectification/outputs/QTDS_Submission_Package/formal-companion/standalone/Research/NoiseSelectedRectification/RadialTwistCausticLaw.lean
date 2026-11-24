import Research.NoiseSelectedRectification.RadialTwistDissipation
import Research.NoiseSelectedRectification.CausticGaussianTail
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Law-level nullity and exact Gaussian tail of radial-twist caustics

The midpoint interpolation fails to be globally injective on an explicit
circle.  This file proves that every squared-radius level set is null for
planar Lebesgue measure and hence for the standard Gaussian measure used by the
radial-twist model. It also derives the exact planar Gaussian radial-tail
probability and connects the actual core-tail mass to a beyond-all-orders
little-oh theorem. Global invertibility still fails; nullity and rare mass do
not by themselves prove almost-everywhere injectivity of the interpolation,
and law-based conditional expectations may remain multi-branch.
-/

namespace VPSP.RadialTwistCausticLaw

open MeasureTheory
open Polynomial
open Real Set Filter Topology
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistDissipation

noncomputable section

def radialLevelSet (R : ℝ) : Set (ℝ × ℝ) :=
  {z | radiusSquared z = R}

theorem measurableSet_radialLevelSet (R : ℝ) :
    MeasurableSet (radialLevelSet R) := by
  have hcontinuous : Continuous radiusSquared := by
    unfold radiusSquared
    fun_prop
  exact (isClosed_eq hcontinuous continuous_const).measurableSet

/-- A vertical section of a squared-radius level set is finite.  The proof
uses the roots of the nonzero polynomial `Y² + x² - R`, avoiding any case
split on the sign of `R-x²`. -/
theorem finite_verticalSection_radialLevelSet (R x : ℝ) :
    Set.Finite {y : ℝ | radiusSquared (x, y) = R} := by
  let p : ℝ[X] := X ^ 2 + C (x ^ 2 - R)
  have hp : p ≠ 0 := by
    dsimp [p]
    intro hpzero
    have hcoeff := congrArg (fun q : ℝ[X] => q.coeff 2) hpzero
    have hleading : (X ^ 2 + C (x ^ 2 - R) : ℝ[X]).coeff 2 = 1 := by
      rw [coeff_add, coeff_X_pow, coeff_C]
      norm_num
    rw [hleading] at hcoeff
    norm_num at hcoeff
  have hroots : Set.Finite {y : ℝ | IsRoot p y} := finite_setOf_isRoot hp
  apply hroots.subset
  intro y hy
  change IsRoot p y
  rw [IsRoot]
  simp [p, radiusSquared] at hy ⊢
  linarith

/-- Every Euclidean circle expressed through `radiusSquared` has zero planar
Lebesgue measure.  This is proved in the product coordinates actually used by
the model, not by silently identifying the product max norm with a Euclidean
metric sphere. -/
theorem volume_radialLevelSet_zero (R : ℝ) :
    (volume : Measure (ℝ × ℝ)) (radialLevelSet R) = 0 := by
  rw [Measure.volume_eq_prod]
  apply Measure.measure_prod_null_of_ae_null (measurableSet_radialLevelSet R)
  filter_upwards [] with x
  change (volume : Measure ℝ) {y : ℝ | radiusSquared (x, y) = R} = 0
  exact (finite_verticalSection_radialLevelSet R x).measure_zero volume

/-- The normalized standard planar Gaussian is absolutely continuous with
respect to planar Lebesgue measure because it is defined by `withDensity`. -/
theorem standardGaussianMeasure_absolutelyContinuous_volume :
    standardGaussianMeasure ≪ (volume : Measure (ℝ × ℝ)) := by
  unfold standardGaussianMeasure
  exact withDensity_absolutelyContinuous volume standardGaussianDensity

/-- Consequently every squared-radius level set is null under the exact
standard Gaussian law used by the radial-twist family. -/
theorem standardGaussianMeasure_radialLevelSet_zero (R : ℝ) :
    standardGaussianMeasure (radialLevelSet R) = 0 := by
  exact standardGaussianMeasure_absolutelyContinuous_volume
    (volume_radialLevelSet_zero R)

theorem positive_causticCircle_standardGaussian_null {κ : ℝ} (_hκ : 0 < κ) :
    standardGaussianMeasure
      {z : ℝ × ℝ | radiusSquared z = 4 + Real.pi / κ} = 0 := by
  simpa [radialLevelSet] using
    standardGaussianMeasure_radialLevelSet_zero (4 + Real.pi / κ)

theorem negative_causticCircle_standardGaussian_null {κ : ℝ} (_hκ : κ < 0) :
    standardGaussianMeasure
      {z : ℝ × ℝ | radiusSquared z = 4 - Real.pi / κ} = 0 := by
  simpa [radialLevelSet] using
    standardGaussianMeasure_radialLevelSet_zero (4 - Real.pi / κ)

/-- Unified law-level statement for the first caustic radius of any nonzero
twist amplitude. -/
theorem causticCircle_standardGaussian_null {κ : ℝ} (_hκ : κ ≠ 0) :
    standardGaussianMeasure
      {z : ℝ × ℝ | radiusSquared z = 4 + Real.pi / |κ|} = 0 := by
  simpa [radialLevelSet] using
    standardGaussianMeasure_radialLevelSet_zero (4 + Real.pi / |κ|)

/-- A standard-Gaussian sample avoids the explicit first caustic circle almost
surely.  This is weaker than almost-everywhere injectivity of the interpolation
and is stated separately for that reason. -/
theorem ae_radiusSquared_ne_causticRadius {κ : ℝ} (hκ : κ ≠ 0) :
    ∀ᵐ z ∂standardGaussianMeasure,
      radiusSquared z ≠ 4 + Real.pi / |κ| := by
  rw [ae_iff]
  simpa only [not_ne_iff] using causticCircle_standardGaussian_null hκ

/-! ## Exact radial-tail law

The null-circle result above is qualitative.  The next results compute the
mass outside every nonnegative squared-radius threshold exactly.  In
particular, they turn the scalar asymptotic in `CausticGaussianTail` into a
statement about the actual Gaussian probability law used by this model.
-/

def openRadialTail (R : ℝ) : Set (ℝ × ℝ) :=
  {z | R < radiusSquared z}

def closedRadialTail (R : ℝ) : Set (ℝ × ℝ) :=
  {z | R ≤ radiusSquared z}

def standardGaussianDensityReal (z : ℝ × ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-(radiusSquared z) / 2)

private def polarGaussianIntegrand (p : ℝ × ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * p.1 * Real.exp (-(p.1 ^ 2) / 2)

theorem measurableSet_openRadialTail (R : ℝ) :
    MeasurableSet (openRadialTail R) := by
  exact (isOpen_lt continuous_const (by unfold radiusSquared; fun_prop)).measurableSet

theorem measurableSet_closedRadialTail (R : ℝ) :
    MeasurableSet (closedRadialTail R) := by
  exact (isClosed_le continuous_const (by unfold radiusSquared; fun_prop)).measurableSet

/-- The one-dimensional radial integral after the polar Jacobian has been
included.  This is the analytic core of the exact two-dimensional tail law. -/
theorem radialGaussianIntegral_Ioi (a : ℝ) :
    ∫ r : ℝ in Ioi a, r * Real.exp (-(r ^ 2) / 2) =
      Real.exp (-(a ^ 2) / 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -Real.exp (-(y ^ 2) / 2))
      (x * Real.exp (-(x ^ 2) / 2)) x := by
    intro x
    have hinner : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
      have hraw := (hasDerivAt_pow 2 x).neg.div_const 2
      apply hraw.congr_deriv
      ring
    have h := hinner.exp.neg
    apply h.congr_deriv
    ring
  have hi : IntegrableOn (fun x : ℝ => x * Real.exp (-(x ^ 2) / 2)) (Ioi a) := by
    have h := integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    have heq : Integrable (fun x : ℝ => x * Real.exp (-(x ^ 2) / 2)) := by
      apply h.congr
      filter_upwards with x
      congr 2
      ring
    exact heq.integrableOn
  have ht : Tendsto (fun y : ℝ => -Real.exp (-(y ^ 2) / 2)) atTop (𝓝 0) := by
    have hp : Tendsto (fun y : ℝ => -(y ^ 2) / 2) atTop atBot := by
      have h := (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
        (by norm_num : (-1 / 2 : ℝ) < 0)
      convert h using 1
      funext y
      ring
    simpa using (Real.tendsto_exp_atBot.comp hp).neg
  convert integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi ht using 1
  ring

/-- Exact real integral of the normalized planar Gaussian density over the
open squared-radius tail. -/
theorem integral_standardGaussianDensityReal_openRadialTail
    (R : ℝ) (hR : 0 ≤ R) :
    ∫ z in openRadialTail R, standardGaussianDensityReal z =
      Real.exp (-R / 2) := by
  have htail := measurableSet_openRadialTail R
  rw [← integral_indicator htail]
  rw [← integral_comp_polarCoord_symm]
  have htarget : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hprod : MeasurableSet (Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  calc
    (∫ p in polarCoord.target,
        p.1 • (openRadialTail R).indicator standardGaussianDensityReal (polarCoord.symm p)) =
        ∫ p in (Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi),
          polarGaussianIntegrand p := by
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
          unfold standardGaussianDensityReal polarGaussianIntegrand
          rw [hrs]
          simp [smul_eq_mul]
          ring
        · have hpB : p ∉ Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := by
            intro h
            exact hb h.1
          have hnTail : polarCoord.symm p ∉ openRadialTail R := by
            exact fun hh => hb (hevent.mp hh)
          rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hpB,
            Set.indicator_of_notMem hnTail]
          simp
      · have hpB : p ∉ Ioi (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := by
          intro hb
          apply hp
          exact ⟨lt_of_le_of_lt (Real.sqrt_nonneg R) hb.1, hb.2⟩
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpB]
    _ = Real.exp (-R / 2) := by
      unfold polarGaussianIntegrand
      rw [show (fun p : ℝ × ℝ =>
          (2 * Real.pi)⁻¹ * p.1 * Real.exp (-(p.1 ^ 2) / 2)) =
        fun p => ((2 * Real.pi)⁻¹ * p.1 * Real.exp (-(p.1 ^ 2) / 2)) * (1 : ℝ) by
          funext p
          ring]
      rw [Measure.volume_eq_prod, setIntegral_prod_mul
        (fun r : ℝ => (2 * Real.pi)⁻¹ * r * Real.exp (-(r ^ 2) / 2))
        (fun _ : ℝ => (1 : ℝ)) (Ioi (Real.sqrt R)) (Ioo (-Real.pi) Real.pi)]
      have hr : ∫ x : ℝ in Ioi (Real.sqrt R), x * Real.exp (-(x ^ 2) / 2) =
          Real.exp (-R / 2) := by
        rw [radialGaussianIntegral_Ioi, Real.sq_sqrt hR]
      have hrnorm : ∫ x : ℝ in Ioi (Real.sqrt R),
          (2 * Real.pi)⁻¹ * x * Real.exp (-(x ^ 2) / 2) =
          (2 * Real.pi)⁻¹ * Real.exp (-R / 2) := by
        rw [show (fun x : ℝ => (2 * Real.pi)⁻¹ * x * Real.exp (-(x ^ 2) / 2)) =
          fun x => (2 * Real.pi)⁻¹ * (x * Real.exp (-(x ^ 2) / 2)) by
            funext x
            ring]
        rw [integral_const_mul, hr]
      have htheta : ∫ _y : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ) =
          2 * Real.pi := by
        rw [integral_const]
        simp [Real.pi_pos.le]
        ring
      rw [hrnorm, htheta]
      field_simp [Real.pi_ne_zero]

private theorem integrable_standardGaussianDensityReal :
    Integrable standardGaussianDensityReal := by
  have hf : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) := by
    have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    apply h.congr
    filter_upwards with x
    congr 1
    ring
  have h := (hf.mul_prod hf).const_mul ((2 * Real.pi)⁻¹)
  rw [Measure.volume_eq_prod]
  apply h.congr
  filter_upwards with z
  unfold standardGaussianDensityReal radiusSquared
  rw [← Real.exp_add]
  congr 1
  ring_nf

/-- Exact standard-Gaussian probability of the open radial tail. -/
theorem standardGaussianMeasure_openRadialTail
    (R : ℝ) (hR : 0 ≤ R) :
    standardGaussianMeasure (openRadialTail R) =
      ENNReal.ofReal (Real.exp (-R / 2)) := by
  have htail := measurableSet_openRadialTail R
  rw [standardGaussianMeasure, withDensity_apply _ htail]
  have hind : Integrable ((openRadialTail R).indicator standardGaussianDensityReal) :=
    integrable_standardGaussianDensityReal.integrableOn.integrable_indicator htail
  have hnonneg : 0 ≤ᵐ[volume] (openRadialTail R).indicator standardGaussianDensityReal := by
    filter_upwards with z
    by_cases hz : z ∈ openRadialTail R
    · rw [Set.indicator_of_mem hz]
      unfold standardGaussianDensityReal
      positivity
    · simp [hz]
  have hconv := ofReal_integral_eq_lintegral_ofReal hind hnonneg
  rw [integral_indicator htail,
    integral_standardGaussianDensityReal_openRadialTail R hR] at hconv
  have hindicator :
      (fun z => ENNReal.ofReal ((openRadialTail R).indicator standardGaussianDensityReal z)) =
        (openRadialTail R).indicator standardGaussianDensity := by
    funext z
    by_cases hz : z ∈ openRadialTail R <;>
      simp [hz, standardGaussianDensity, standardGaussianDensityReal]
  rw [hindicator, lintegral_indicator htail] at hconv
  exact hconv.symm

/-- Open and closed radial tails have the same probability because their
difference is exactly one null circle. -/
theorem standardGaussianMeasure_closedRadialTail
    (R : ℝ) (hR : 0 ≤ R) :
    standardGaussianMeasure (closedRadialTail R) =
      ENNReal.ofReal (Real.exp (-R / 2)) := by
  have hboundary : ∀ᵐ z ∂standardGaussianMeasure, radiusSquared z ≠ R := by
    rw [ae_iff]
    simpa [radialLevelSet] using standardGaussianMeasure_radialLevelSet_zero R
  have heq : closedRadialTail R =ᵐ[standardGaussianMeasure] openRadialTail R := by
    filter_upwards [hboundary] with z hz
    change (R ≤ radiusSquared z) = (R < radiusSquared z)
    apply propext
    constructor
    · intro h
      exact lt_of_le_of_ne h (Ne.symm hz)
    · exact le_of_lt
  rw [measure_congr heq]
  exact standardGaussianMeasure_openRadialTail R hR

/-- The actual Gaussian tail probability, represented as a real number, at a
core threshold `4 + alpha/kappa`. -/
def coreTailMass (alpha kappa : ℝ) : ℝ :=
  (standardGaussianMeasure (closedRadialTail (4 + alpha / kappa))).toReal

theorem coreTailMass_eq
    {alpha kappa : ℝ} (halpha : 0 < alpha) (hkappa : 0 < kappa) :
    coreTailMass alpha kappa =
      Real.exp (-2) * Real.exp (-(alpha / 2) / kappa) := by
  have hthreshold : 0 ≤ 4 + alpha / kappa := by positivity
  rw [coreTailMass, standardGaussianMeasure_closedRadialTail _ hthreshold]
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [← Real.exp_add]
  congr 1
  field_simp [ne_of_gt hkappa]
  ring

/-- The genuine Gaussian core-tail probability is beyond every algebraic
order as the positive twist parameter tends to zero. -/
theorem coreTailMass_isLittleO_power_nhdsGT_zero
    {alpha : ℝ} (halpha : 0 < alpha) (N : ℕ) :
    coreTailMass alpha =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  have hscalar := VPSP.CausticGaussianTail.tail_isLittleO_power_nhdsGT_zero
    (a := alpha / 2) (by positivity) N
  have hscaled := hscalar.const_mul_left (Real.exp (-2))
  apply hscaled.congr'
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    exact (coreTailMass_eq halpha hkappa).symm
  · exact Filter.Eventually.of_forall fun _ => rfl

/-- Specialization to the first positive radial-twist caustic threshold
`4 + pi/kappa`. -/
theorem causticTailMass_isLittleO_power_nhdsGT_zero (N : ℕ) :
    coreTailMass Real.pi =o[𝓝[>] (0 : ℝ)] (fun kappa : ℝ => kappa ^ N) := by
  exact coreTailMass_isLittleO_power_nhdsGT_zero Real.pi_pos N

end

end VPSP.RadialTwistCausticLaw

#print axioms VPSP.RadialTwistCausticLaw.finite_verticalSection_radialLevelSet
#print axioms VPSP.RadialTwistCausticLaw.volume_radialLevelSet_zero
#print axioms VPSP.RadialTwistCausticLaw.standardGaussianMeasure_absolutelyContinuous_volume
#print axioms VPSP.RadialTwistCausticLaw.causticCircle_standardGaussian_null
#print axioms VPSP.RadialTwistCausticLaw.ae_radiusSquared_ne_causticRadius
#print axioms VPSP.RadialTwistCausticLaw.radialGaussianIntegral_Ioi
#print axioms VPSP.RadialTwistCausticLaw.standardGaussianMeasure_openRadialTail
#print axioms VPSP.RadialTwistCausticLaw.standardGaussianMeasure_closedRadialTail
#print axioms VPSP.RadialTwistCausticLaw.coreTailMass_isLittleO_power_nhdsGT_zero
#print axioms VPSP.RadialTwistCausticLaw.causticTailMass_isLittleO_power_nhdsGT_zero
