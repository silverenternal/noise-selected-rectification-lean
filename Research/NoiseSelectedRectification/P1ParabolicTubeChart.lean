import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Prod
import Research.NoiseSelectedRectification.P1GaussianNormalProfile
import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian

/-!
# A non-radial nonlinear clean-fibre chart

This file is a concrete non-radial check on the geometric language proposed
for P1.  The forward map `F(x,y) = y - x^2` has the noncompact parabolic
zero fibre.  Its global chart `(s,v) |-> (s, s^2 + v)` has exact normal
residual `v` and unit Jacobian.  Thus neither the normal estimate nor the
Jacobian factor is inherited from the radial-circle symmetry.

It is deliberately an *instance*, not the sought arbitrary-fibre theorem:
the missing general result is to obtain comparable measurable coordinates and
the `pi/J` complexity from intrinsic hypotheses rather than from this explicit
polynomial formula.
-/

namespace VPSP.P1ParabolicTubeChart

open MeasureTheory Set

noncomputable section

/-- A genuinely nonlinear, non-radial forward map. -/
def parabolicForward (x : ℝ × ℝ) : ℝ := x.2 - x.1 ^ 2

/-- Global tangent--normal coordinates of the parabolic zero fibre. -/
def parabolicTubeCoordinate (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, z.1 ^ 2 + z.2)

/-- Explicit inverse of the global parabolic tube chart. -/
def parabolicTubeInverse (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1, x.2 - x.1 ^ 2)

theorem parabolicForward_tubeCoordinate (z : ℝ × ℝ) :
    parabolicForward (parabolicTubeCoordinate z) = z.2 := by
  simp [parabolicForward, parabolicTubeCoordinate]

theorem parabolicTubeCoordinate_inverse (x : ℝ × ℝ) :
    parabolicTubeCoordinate (parabolicTubeInverse x) = x := by
  ext <;> simp [parabolicTubeCoordinate, parabolicTubeInverse]

theorem parabolicTubeInverse_coordinate (z : ℝ × ℝ) :
    parabolicTubeInverse (parabolicTubeCoordinate z) = z := by
  ext <;> simp [parabolicTubeCoordinate, parabolicTubeInverse]

theorem parabolicTubeCoordinate_bijective : Function.Bijective parabolicTubeCoordinate := by
  constructor
  · intro a b hab
    have hfirst : a.1 = b.1 := by
      simpa [parabolicTubeCoordinate] using congrArg Prod.fst hab
    have hsecond : a.1 ^ 2 + a.2 = b.1 ^ 2 + b.2 := by
      simpa [parabolicTubeCoordinate] using congrArg Prod.snd hab
    apply Prod.ext hfirst
    rw [hfirst] at hsecond
    nlinarith
  · intro x
    exact ⟨parabolicTubeInverse x, parabolicTubeCoordinate_inverse x⟩

/-- The actual Fréchet derivative of the global parabolic chart. -/
def parabolicTubeCoordinateDerivative (z : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1, 0; 2 * z.1, 1]).toContinuousLinearMap

theorem hasFDerivAt_parabolicTubeCoordinate (z : ℝ × ℝ) :
    HasFDerivAt parabolicTubeCoordinate (parabolicTubeCoordinateDerivative z) z := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hsecond := (hfst.pow 2).add hsnd
  unfold parabolicTubeCoordinate parabolicTubeCoordinateDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  · simp
  · simp

/-- The signed Jacobian determinant of the actual chart derivative is one. -/
theorem parabolicTubeCoordinateDerivative_det (z : ℝ × ℝ) :
    (parabolicTubeCoordinateDerivative z).det = 1 := by
  unfold parabolicTubeCoordinateDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring

theorem parabolicTubeCoordinateDerivative_det_pos (z : ℝ × ℝ) :
    0 < (parabolicTubeCoordinateDerivative z).det := by
  rw [parabolicTubeCoordinateDerivative_det]
  norm_num

/-- The nonlinear chart preserves the actual two-dimensional Lebesgue volume.
This is a theorem about the concrete global chart, not an informal appeal to
its determinant: it is obtained as a measurable skew product of translations
in the normal coordinate. -/
theorem measurePreserving_parabolicTubeCoordinate :
    MeasurePreserving parabolicTubeCoordinate
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hskew :
      MeasurePreserving
        (fun z : ℝ × ℝ => (z.1, z.1 ^ 2 + z.2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine MeasurePreserving.skew_product (g := fun s v : ℝ => s ^ 2 + v)
      (MeasurePreserving.id (volume : Measure ℝ)) ?_ ?_
    · fun_prop
    · filter_upwards with s
      exact (measurePreserving_add_left volume (s ^ 2)).map_eq
  change MeasurePreserving
    (fun z : ℝ × ℝ => (z.1, z.1 ^ 2 + z.2))
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
  exact hskew

theorem parabolicTubeCoordinate_measurableEmbedding :
    MeasurableEmbedding parabolicTubeCoordinate := by
  apply Continuous.measurableEmbedding
  · change Continuous (fun z : ℝ × ℝ => (z.1, z.1 ^ 2 + z.2))
    fun_prop
  · exact parabolicTubeCoordinate_bijective.injective

/-- Exact change of variables for integrable ambient observables under the
non-radial chart.  This is the integration bridge which a general measurable
tube/Jacobian theorem must abstract. -/
theorem integral_comp_parabolicTubeCoordinate (f : ℝ × ℝ → ℝ) :
    ∫ z : ℝ × ℝ, f (parabolicTubeCoordinate z) ∂((volume : Measure ℝ).prod volume) =
      ∫ x : ℝ × ℝ, f x ∂((volume : Measure ℝ).prod volume) := by
  exact measurePreserving_parabolicTubeCoordinate.integral_comp
    parabolicTubeCoordinate_measurableEmbedding f

/-- The same exact change of variables stated with ambient two-dimensional
Lebesgue volume. -/
theorem integral_comp_parabolicTubeCoordinate_volume (f : ℝ × ℝ → ℝ) :
    ∫ z : ℝ × ℝ, f (parabolicTubeCoordinate z) = ∫ x : ℝ × ℝ, f x := by
  rw [Measure.volume_eq_prod]
  exact integral_comp_parabolicTubeCoordinate f

/-- The preceding unit-Jacobian formula is also an instance of the reusable
variable-Jacobian bridge, not a special property of the skew-product proof. -/
theorem integral_comp_parabolicTubeCoordinate_volume_byJacobian (f : ℝ × ℝ → ℝ) :
    ∫ z : ℝ × ℝ, f (parabolicTubeCoordinate z) = ∫ x : ℝ × ℝ, f x := by
  simpa only [parabolicTubeCoordinateDerivative_det, abs_one, one_mul] using
    (VPSP.P1TwoVariableTubeJacobian.integral_eq_integral_abs_det_fderiv_mul
      parabolicTubeCoordinate parabolicTubeCoordinateDerivative
      hasFDerivAt_parabolicTubeCoordinate parabolicTubeCoordinate_bijective f).symm

/-- Exact local change of variables on every measurable parabolic tube.  This
is the local-atlas form used by the general theorem, rather than the global
volume-preserving convenience available for this particular chart. -/
theorem integralOn_parabolicTubeImage_eq (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (f : ℝ × ℝ → ℝ) :
    ∫ x in parabolicTubeCoordinate '' s, f x =
      ∫ z in s, f (parabolicTubeCoordinate z) := by
  simpa only [parabolicTubeCoordinateDerivative_det, abs_one, one_mul] using
    (VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
      parabolicTubeCoordinate parabolicTubeCoordinateDerivative s hs
      (fun z _ => (hasFDerivAt_parabolicTubeCoordinate z).hasFDerivWithinAt)
      parabolicTubeCoordinate_bijective.injective.injOn f)

/-- Local integrability of an ambient observable is exactly the integrability
of its pulled-back profile on a measurable parabolic tube. -/
theorem integrableOn_parabolicTubeImage_iff (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (f : ℝ × ℝ → ℝ) :
    IntegrableOn f (parabolicTubeCoordinate '' s) volume ↔
      IntegrableOn (fun z => f (parabolicTubeCoordinate z)) s volume := by
  simpa only [parabolicTubeCoordinateDerivative_det, abs_one, one_mul] using
    (VPSP.P1TwoVariableTubeJacobian.integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
      parabolicTubeCoordinate parabolicTubeCoordinateDerivative s hs
      (fun z _ => (hasFDerivAt_parabolicTubeCoordinate z).hasFDerivWithinAt)
      parabolicTubeCoordinate_bijective.injective.injOn f)

/-- The parabolic fibre is the exact global zero set of the forward map. -/
theorem parabolicForward_eq_zero_iff (x : ℝ × ℝ) :
    parabolicForward x = 0 ↔ ∃ s : ℝ, x = parabolicTubeCoordinate (s, 0) := by
  constructor
  · intro hx
    refine ⟨x.1, ?_⟩
    apply Prod.ext <;> simp [parabolicTubeCoordinate, parabolicForward] at *
    nlinarith
  · rintro ⟨s, rfl⟩
    simp [parabolicForward, parabolicTubeCoordinate]

/-- Near-level coverage is exact: the preimage of a normal window is the
image of the corresponding global tube strip. -/
theorem preimage_parabolicForward_normalWindow (delta : ℝ) :
    {x : ℝ × ℝ | |parabolicForward x| ≤ delta} =
      parabolicTubeCoordinate '' (Set.univ ×ˢ Set.Icc (-delta) delta) := by
  ext x
  constructor
  · intro hx
    refine ⟨parabolicTubeInverse x, ?_, parabolicTubeCoordinate_inverse x⟩
    constructor
    · simp
    · exact abs_le.mp (by simpa [parabolicTubeInverse, parabolicForward] using hx)
  · rintro ⟨z, hz, rfl⟩
    change |parabolicForward (parabolicTubeCoordinate z)| ≤ delta
    rw [parabolicForward_tubeCoordinate]
    exact abs_le.mpr (by simpa using hz.2)

/-- The nonlinear normal residual is exactly linear with normal scale one;
the quadratic remainder vanishes identically. -/
theorem parabolicTube_exact_normal_residual (s v : ℝ) :
    parabolicForward (parabolicTubeCoordinate (s, v)) -
      parabolicForward (parabolicTubeCoordinate (s, 0)) = v := by
  simp [parabolicForward_tubeCoordinate]

/-- The actual Gaussian likelihood in the normal coordinate is exactly a
one-dimensional Gaussian, with no radial symmetry or linearized surrogate. -/
theorem parabolicTube_actual_gaussian_likelihood (s v epsilon : ℝ) :
    Real.exp (-(parabolicForward (parabolicTubeCoordinate (s, v)) ^ 2) /
      (2 * epsilon ^ 2)) =
      Real.exp (-(v ^ 2) / (2 * epsilon ^ 2)) := by
  rw [parabolicForward_tubeCoordinate]

/-- The normal likelihood profile in the parabolic chart. -/
def parabolicNormalGaussian (epsilon v : ℝ) : ℝ :=
  Real.exp (-(v ^ 2) / (2 * epsilon ^ 2))

theorem integrable_parabolicNormalGaussian {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (parabolicNormalGaussian epsilon) volume := by
  have hcoefficient : 0 < 1 / (2 * epsilon ^ 2) := by positivity
  convert integrable_exp_neg_mul_sq hcoefficient using 1
  funext v
  unfold parabolicNormalGaussian
  congr 1
  ring

/-- Exact normal mass at the physical noise scale.  This exposes the genuine
`O(epsilon)` factor of the non-radial tube rather than hiding it in a generic
integrability statement. -/
theorem integral_parabolicNormalGaussian {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ v : ℝ, parabolicNormalGaussian epsilon v = Real.sqrt (2 * Real.pi) * epsilon := by
  calc
    ∫ v : ℝ, parabolicNormalGaussian epsilon v =
        ∫ v : ℝ, Real.exp (-(1 / (2 * epsilon ^ 2)) * v ^ 2) := by
      congr 1
      funext v
      unfold parabolicNormalGaussian
      congr 1
      field_simp [ne_of_gt hepsilon]
    _ = Real.sqrt (Real.pi / (1 / (2 * epsilon ^ 2))) :=
      integral_gaussian (1 / (2 * epsilon ^ 2))
    _ = Real.sqrt (2 * Real.pi) * epsilon := by
      have hmass := VPSP.P1GaussianNormalProfile.gaussianMass_halfLinearScale
        (a := 2) (epsilon := epsilon) (by norm_num) hepsilon
      convert hmass using 1 <;> ring_nf

/-- Gaussian prior weight restricted to the parabolic fibre. -/
def parabolicTangentialGaussian (s : ℝ) : ℝ :=
  Real.exp (-(s ^ 2 + s ^ 4) / 2)

theorem parabolicTangentialGaussian_nonneg (s : ℝ) :
    0 ≤ parabolicTangentialGaussian s := Real.exp_nonneg _

/-- The exact Gaussian source weight along the nonlinear fibre is controlled
by an ordinary one-dimensional Gaussian. -/
theorem parabolicTangentialGaussian_le_gaussian (s : ℝ) :
    parabolicTangentialGaussian s ≤ Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
  unfold parabolicTangentialGaussian
  apply Real.exp_le_exp.mpr
  have hs4 : 0 ≤ s ^ 4 := by positivity
  ring_nf
  linarith

/-- The non-radial fibre has finite Gaussian-weighted tangential size. -/
theorem integrable_parabolicTangentialGaussian :
    Integrable parabolicTangentialGaussian volume := by
  have hgaussian : Integrable (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hcontinuous : Continuous parabolicTangentialGaussian := by
    unfold parabolicTangentialGaussian
    fun_prop
  refine hgaussian.mono' ?_ ?_
  · exact hcontinuous.aestronglyMeasurable
  · filter_upwards with s
    rw [Real.norm_of_nonneg (parabolicTangentialGaussian_nonneg s)]
    exact parabolicTangentialGaussian_le_gaussian s

/-- In chart coordinates the non-radial clean fibre has a genuinely
integrable tangential-normal likelihood product.  The two factors are the
actual nonlinear map's normal likelihood and the source Gaussian restricted
to the fibre; no radial-circle identity is used. -/
theorem integrable_parabolicCoordinateLikelihood {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (fun z : ℝ × ℝ =>
      parabolicTangentialGaussian z.1 * parabolicNormalGaussian epsilon z.2) volume := by
  rw [Measure.volume_eq_prod]
  exact integrable_parabolicTangentialGaussian.mul_prod
    (integrable_parabolicNormalGaussian hepsilon)

/-- The ambient, source-weighted likelihood of the actual nonlinear map.  In
the tube chart it is *definitionally* the tangential-normal product already
proved integrable above. -/
def parabolicAmbientLikelihood (epsilon : ℝ) (x : ℝ × ℝ) : ℝ :=
  parabolicTangentialGaussian x.1 *
    parabolicNormalGaussian epsilon (parabolicForward x)

theorem parabolicAmbientLikelihood_coordinate (epsilon : ℝ) (z : ℝ × ℝ) :
    parabolicAmbientLikelihood epsilon (parabolicTubeCoordinate z) =
      parabolicTangentialGaussian z.1 * parabolicNormalGaussian epsilon z.2 := by
  unfold parabolicAmbientLikelihood
  change parabolicTangentialGaussian z.1 *
      parabolicNormalGaussian epsilon (parabolicForward (parabolicTubeCoordinate z)) =
    parabolicTangentialGaussian z.1 * parabolicNormalGaussian epsilon z.2
  rw [parabolicForward_tubeCoordinate]

theorem continuous_parabolicAmbientLikelihood (epsilon : ℝ) :
    Continuous (parabolicAmbientLikelihood epsilon) := by
  have htangential : Continuous parabolicTangentialGaussian := by
    unfold parabolicTangentialGaussian
    fun_prop
  have hnormal : Continuous (parabolicNormalGaussian epsilon) := by
    unfold parabolicNormalGaussian
    fun_prop
  have hforward : Continuous parabolicForward := by
    unfold parabolicForward
    fun_prop
  exact (htangential.comp continuous_fst).mul (hnormal.comp hforward)

/-- The coordinate integrability statement is an actual ambient integrability
statement, not merely a formal product estimate: it is transported through
the proven volume-preserving nonlinear chart. -/
theorem integrable_parabolicAmbientLikelihood {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (parabolicAmbientLikelihood epsilon) volume := by
  rw [Measure.volume_eq_prod]
  have hcoordinate :
      Integrable (fun z : ℝ × ℝ =>
        parabolicTangentialGaussian z.1 * parabolicNormalGaussian epsilon z.2)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [Measure.volume_eq_prod] using
      (integrable_parabolicCoordinateLikelihood hepsilon)
  have hmeas :
      AEStronglyMeasurable (parabolicAmbientLikelihood epsilon)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (continuous_parabolicAmbientLikelihood epsilon).aestronglyMeasurable
  have hcomp :
      Integrable (parabolicAmbientLikelihood epsilon ∘ parabolicTubeCoordinate)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hfun :
        parabolicAmbientLikelihood epsilon ∘ parabolicTubeCoordinate =
          fun z : ℝ × ℝ =>
            parabolicTangentialGaussian z.1 * parabolicNormalGaussian epsilon z.2 := by
      funext z
      exact parabolicAmbientLikelihood_coordinate epsilon z
    rw [hfun]
    exact hcoordinate
  exact (measurePreserving_parabolicTubeCoordinate.integrable_comp hmeas).mp hcomp

/-- Exact ambient-to-chart integration for the non-radial nonlinear
source-weighted likelihood. -/
theorem integral_parabolicAmbientLikelihood (epsilon : ℝ) :
    ∫ x : ℝ × ℝ, parabolicAmbientLikelihood epsilon x =
      ∫ z : ℝ × ℝ,
        parabolicTangentialGaussian z.1 * parabolicNormalGaussian epsilon z.2 := by
  rw [Measure.volume_eq_prod]
  calc
    ∫ x : ℝ × ℝ, parabolicAmbientLikelihood epsilon x ∂((volume : Measure ℝ).prod volume) =
        ∫ z : ℝ × ℝ,
          parabolicAmbientLikelihood epsilon (parabolicTubeCoordinate z) ∂((volume : Measure ℝ).prod volume) :=
      (integral_comp_parabolicTubeCoordinate (parabolicAmbientLikelihood epsilon)).symm
    _ = ∫ z : ℝ × ℝ,
          parabolicTangentialGaussian z.1 * parabolicNormalGaussian epsilon z.2 ∂((volume : Measure ℝ).prod volume) := by
      apply integral_congr_ae
      filter_upwards with z
      exact parabolicAmbientLikelihood_coordinate epsilon z

end

end VPSP.P1ParabolicTubeChart

#print axioms VPSP.P1ParabolicTubeChart.parabolicTubeCoordinate_bijective
#print axioms VPSP.P1ParabolicTubeChart.hasFDerivAt_parabolicTubeCoordinate
#print axioms VPSP.P1ParabolicTubeChart.parabolicTubeCoordinateDerivative_det
#print axioms VPSP.P1ParabolicTubeChart.measurePreserving_parabolicTubeCoordinate
#print axioms VPSP.P1ParabolicTubeChart.integral_comp_parabolicTubeCoordinate_volume
#print axioms VPSP.P1ParabolicTubeChart.integral_comp_parabolicTubeCoordinate_volume_byJacobian
#print axioms VPSP.P1ParabolicTubeChart.integralOn_parabolicTubeImage_eq
#print axioms VPSP.P1ParabolicTubeChart.integrableOn_parabolicTubeImage_iff
#print axioms VPSP.P1ParabolicTubeChart.preimage_parabolicForward_normalWindow
#print axioms VPSP.P1ParabolicTubeChart.integrable_parabolicTangentialGaussian
#print axioms VPSP.P1ParabolicTubeChart.integrable_parabolicCoordinateLikelihood
#print axioms VPSP.P1ParabolicTubeChart.integrable_parabolicAmbientLikelihood
#print axioms VPSP.P1ParabolicTubeChart.integral_parabolicAmbientLikelihood
