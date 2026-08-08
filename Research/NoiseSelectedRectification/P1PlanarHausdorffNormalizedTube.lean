import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A Hausdorff-normalized planar normal tube

The square-chart determinant in a tube formula is not automatically the
Hausdorff density of the fibre coordinate.  This file records the smallest
fully explicit case where that normalization is proved rather than named:
the tube of an affine line in the Euclidean plane, parametrised by arc length
and displaced along its unit orthogonal normal.

For this chart the zero-normal Jacobian is exactly one.  Consequently the
local COV interface contains no spurious `jPhi(s, 0)` multiplier.  The result
is intentionally a concrete base-plus-normal construction, not an additional
field on the general clean-fibre API.  A nonlinear fibre still needs a proof
that its chart is obtained from a Hausdorff-normalized tangent frame.
-/

namespace VPSP.P1PlanarHausdorffNormalizedTube

open MeasureTheory Set

noncomputable section

/-- Unit tangent of the oriented line with angle `theta`. -/
def planarUnitTangent (theta : ℝ) : ℝ × ℝ :=
  (Real.cos theta, Real.sin theta)

/-- Unit normal obtained by a positive quarter turn of `planarUnitTangent`. -/
def planarUnitNormal (theta : ℝ) : ℝ × ℝ :=
  (-Real.sin theta, Real.cos theta)

/-- The actual arc-length tangent--normal chart.  The first coordinate is
arc length on the fibre, and the second coordinate is Euclidean signed normal
distance. -/
def planarHausdorffTubeCoordinate (theta : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos theta * z.1 - Real.sin theta * z.2,
    Real.sin theta * z.1 + Real.cos theta * z.2)

/-- The true derivative of `planarNormalResidual`, written as a continuous
linear map so the normal scale below is a derivative statement. -/
def planarNormalResidualDerivative (theta : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  -(Real.sin theta • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Real.cos theta) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The signed normal residual associated with the same orthonormal frame. -/
def planarNormalResidual (theta : ℝ) (x : ℝ × ℝ) : ℝ :=
  planarNormalResidualDerivative theta x

/-- The derivative of the actual tube chart. -/
def planarHausdorffTubeDerivative (theta : ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.cos theta, -Real.sin theta;
      Real.sin theta, Real.cos theta]).toContinuousLinearMap

/-- The tangent vector has Euclidean squared norm one. -/
theorem planarUnitTangent_normSq (theta : ℝ) :
    (planarUnitTangent theta).1 ^ 2 + (planarUnitTangent theta).2 ^ 2 = 1 := by
  simp [planarUnitTangent, Real.cos_sq_add_sin_sq]

/-- The normal vector has Euclidean squared norm one. -/
theorem planarUnitNormal_normSq (theta : ℝ) :
    (planarUnitNormal theta).1 ^ 2 + (planarUnitNormal theta).2 ^ 2 = 1 := by
  simp [planarUnitNormal]

/-- The base and normal directions are orthogonal. -/
theorem planarUnitTangent_dot_planarUnitNormal (theta : ℝ) :
    (planarUnitTangent theta).1 * (planarUnitNormal theta).1 +
      (planarUnitTangent theta).2 * (planarUnitNormal theta).2 = 0 := by
  simp [planarUnitTangent, planarUnitNormal]
  ring

/-- The chart is literally the affine base-plus-normal construction, not an
arbitrary square reparameterisation. -/
theorem planarHausdorffTubeCoordinate_eq_base_add_normal (theta s v : ℝ) :
    planarHausdorffTubeCoordinate theta (s, v) =
      (s • planarUnitTangent theta) + v • planarUnitNormal theta := by
  apply Prod.ext <;> simp [planarHausdorffTubeCoordinate, planarUnitTangent,
    planarUnitNormal, smul_eq_mul] <;> ring

/-- The residual in this chart is exactly the physical signed normal
coordinate. -/
theorem planarNormalResidual_tubeCoordinate (theta : ℝ) (z : ℝ × ℝ) :
    planarNormalResidual theta (planarHausdorffTubeCoordinate theta z) = z.2 := by
  simp [planarNormalResidual, planarNormalResidualDerivative, planarHausdorffTubeCoordinate,
    smul_eq_mul]
  ring_nf
  linear_combination (Real.sin_sq_add_cos_sq theta) * z.2

/-- The residual derivative is not a proxy: it is the Frechet derivative of
the actual signed-distance residual at every ambient point. -/
theorem hasFDerivAt_planarNormalResidual (theta : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (planarNormalResidual theta) (planarNormalResidualDerivative theta) x := by
  change HasFDerivAt (planarNormalResidualDerivative theta)
    (planarNormalResidualDerivative theta) x
  exact (planarNormalResidualDerivative theta).hasFDerivAt

/-- The derivative on the unit normal has exact scale one.  Together with
`planarHausdorffTubeDerivative_det_zeroNormal`, this identifies both factors
which reduce the local normal coefficient to literal `pi / J = pi`. -/
theorem planarNormalResidualDerivative_apply_unitNormal (theta : ℝ) :
    planarNormalResidualDerivative theta (planarUnitNormal theta) = 1 := by
  simp [planarNormalResidualDerivative, planarUnitNormal, smul_eq_mul]
  nlinarith [Real.sin_sq_add_cos_sq theta]

/-- The displayed matrix is the true Frechet derivative of the tube chart. -/
theorem hasFDerivAt_planarHausdorffTubeCoordinate (theta : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (planarHausdorffTubeCoordinate theta)
      (planarHausdorffTubeDerivative theta) z := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hfirst := (hfst.const_mul (Real.cos theta)).sub (hsnd.const_mul (Real.sin theta))
  have hsecond := (hfst.const_mul (Real.sin theta)).add (hsnd.const_mul (Real.cos theta))
  unfold planarHausdorffTubeCoordinate planarHausdorffTubeDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfirst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  · simp [smul_eq_mul]
    ring
  · simp [smul_eq_mul]

/-- The exact signed determinant of the orthonormal base--normal chart. -/
theorem planarHausdorffTubeDerivative_det (theta : ℝ) :
    (planarHausdorffTubeDerivative theta).det = 1 := by
  unfold planarHausdorffTubeDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  nlinarith [Real.cos_sq_add_sin_sq theta]

/-- In particular the actual zero-normal Jacobian is one at every point of
the fibre.  This is the required Hausdorff normalization statement. -/
theorem planarHausdorffTubeDerivative_det_zeroNormal (theta _s : ℝ) :
    |(planarHausdorffTubeDerivative theta).det| = 1 := by
  rw [planarHausdorffTubeDerivative_det, abs_one]

/-- Explicit inverse of the oriented orthonormal tube chart. -/
def planarHausdorffTubeInverse (theta : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos theta * x.1 + Real.sin theta * x.2,
    -Real.sin theta * x.1 + Real.cos theta * x.2)

theorem planarHausdorffTubeCoordinate_inverse (theta : ℝ) (x : ℝ × ℝ) :
    planarHausdorffTubeCoordinate theta (planarHausdorffTubeInverse theta x) = x := by
  apply Prod.ext <;> simp [planarHausdorffTubeCoordinate, planarHausdorffTubeInverse]
  · ring_nf
    linear_combination (Real.cos_sq_add_sin_sq theta) * x.1
  · ring_nf
    linear_combination (Real.cos_sq_add_sin_sq theta) * x.2

theorem planarHausdorffTubeInverse_coordinate (theta : ℝ) (z : ℝ × ℝ) :
    planarHausdorffTubeInverse theta (planarHausdorffTubeCoordinate theta z) = z := by
  apply Prod.ext <;> simp [planarHausdorffTubeCoordinate, planarHausdorffTubeInverse]
  · ring_nf
    linear_combination (Real.cos_sq_add_sin_sq theta) * z.1
  · ring_nf
    linear_combination (Real.cos_sq_add_sin_sq theta) * z.2

theorem planarHausdorffTubeCoordinate_bijective (theta : ℝ) :
    Function.Bijective (planarHausdorffTubeCoordinate theta) := by
  constructor
  · intro z w hzw
    rw [← planarHausdorffTubeInverse_coordinate theta z,
      ← planarHausdorffTubeInverse_coordinate theta w, hzw]
  · intro x
    exact ⟨planarHausdorffTubeInverse theta x,
      planarHausdorffTubeCoordinate_inverse theta x⟩

/-- The zero normal slice is exactly the affine clean fibre of the normal
residual.  Thus the unit determinant applies to an actual fibre coordinate,
not merely to an unrelated rotation of the ambient plane. -/
theorem planarNormalResidual_eq_zero_iff (theta : ℝ) (x : ℝ × ℝ) :
    planarNormalResidual theta x = 0 ↔
      ∃ s : ℝ, x = planarHausdorffTubeCoordinate theta (s, 0) := by
  constructor
  · intro hx
    refine ⟨(planarHausdorffTubeInverse theta x).1, ?_⟩
    have hinv : planarHausdorffTubeInverse theta x =
        ((planarHausdorffTubeInverse theta x).1, 0) := by
      apply Prod.ext
      · rfl
      · simpa [planarHausdorffTubeInverse, planarNormalResidual,
          planarNormalResidualDerivative, smul_eq_mul] using hx
    calc
      x = planarHausdorffTubeCoordinate theta (planarHausdorffTubeInverse theta x) :=
        (planarHausdorffTubeCoordinate_inverse theta x).symm
      _ = planarHausdorffTubeCoordinate theta ((planarHausdorffTubeInverse theta x).1, 0) := by
        rw [hinv]
  · rintro ⟨s, rfl⟩
    simpa using planarNormalResidual_tubeCoordinate theta (s, 0)

/-- Local COV for the actual Hausdorff-normalized tube.  The determinant has
been proved to be one, so no unproved `jPhi(s, 0)` factor remains. -/
theorem integralOn_planarHausdorffTubeImage_eq
    (theta : ℝ) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (g : ℝ × ℝ → ℝ) :
    ∫ x in planarHausdorffTubeCoordinate theta '' s, g x =
      ∫ z in s, g (planarHausdorffTubeCoordinate theta z) := by
  simpa only [planarHausdorffTubeDerivative_det, abs_one, one_mul] using
    (VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
      (planarHausdorffTubeCoordinate theta) (fun _ => planarHausdorffTubeDerivative theta)
      s hs (fun z _ => (hasFDerivAt_planarHausdorffTubeCoordinate theta z).hasFDerivWithinAt)
      (planarHausdorffTubeCoordinate_bijective theta).injective.injOn g)

/-- The same COV fact in integrability form. -/
theorem integrableOn_planarHausdorffTubeImage_iff
    (theta : ℝ) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (g : ℝ × ℝ → ℝ) :
    IntegrableOn g (planarHausdorffTubeCoordinate theta '' s) volume ↔
      IntegrableOn (fun z => g (planarHausdorffTubeCoordinate theta z)) s volume := by
  simpa only [planarHausdorffTubeDerivative_det, abs_one, one_mul] using
    (VPSP.P1TwoVariableTubeJacobian.integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
      (planarHausdorffTubeCoordinate theta) (fun _ => planarHausdorffTubeDerivative theta)
      s hs (fun z _ => (hasFDerivAt_planarHausdorffTubeCoordinate theta z).hasFDerivWithinAt)
      (planarHausdorffTubeCoordinate_bijective theta).injective.injOn g)

end

end VPSP.P1PlanarHausdorffNormalizedTube

#print axioms VPSP.P1PlanarHausdorffNormalizedTube.planarHausdorffTubeDerivative_det_zeroNormal
#print axioms VPSP.P1PlanarHausdorffNormalizedTube.planarNormalResidualDerivative_apply_unitNormal
#print axioms VPSP.P1PlanarHausdorffNormalizedTube.integralOn_planarHausdorffTubeImage_eq
#print axioms VPSP.P1PlanarHausdorffNormalizedTube.integrableOn_planarHausdorffTubeImage_iff
