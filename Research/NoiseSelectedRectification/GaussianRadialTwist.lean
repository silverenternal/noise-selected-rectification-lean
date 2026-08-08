import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Nonlinear radial-twist test family

For a radius-dependent angle `a`, `radialTwist a` rotates each circle by the
angle `a(r²)`.  This is the first genuinely nonlinear rearrangement family in
the OU-rectification falsification programme.  The file proves its exact
pointwise algebra: radius preservation, composition, identity, and inverse.

Showing that these maps preserve Gaussian measure requires a polar-coordinate
change-of-variables theorem and is deliberately left as a named analytic
boundary; radius preservation alone is not silently promoted to measure
preservation.
-/

namespace VPSP.GaussianRadialTwist

def radiusSquared (x : ℝ × ℝ) : ℝ :=
  x.1 ^ 2 + x.2 ^ 2

noncomputable def rotate (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * x.1 - Real.sin θ * x.2,
    Real.sin θ * x.1 + Real.cos θ * x.2)

noncomputable def radialTwist (a : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  rotate (a (radiusSquared x)) x

theorem radiusSquared_rotate (θ : ℝ) (x : ℝ × ℝ) :
    radiusSquared (rotate θ x) = radiusSquared x := by
  rw [radiusSquared, rotate, radiusSquared]
  dsimp
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem rotate_add (θ η : ℝ) (x : ℝ × ℝ) :
    rotate η (rotate θ x) = rotate (θ + η) x := by
  ext <;> simp [rotate, Real.cos_add, Real.sin_add] <;> ring

theorem radiusSquared_radialTwist (a : ℝ → ℝ) (x : ℝ × ℝ) :
    radiusSquared (radialTwist a x) = radiusSquared x := by
  exact radiusSquared_rotate _ _

@[simp] theorem radialTwist_zero (x : ℝ × ℝ) :
    radialTwist (fun _ => 0) x = x := by
  simp [radialTwist, rotate]

theorem radialTwist_comp (a b : ℝ → ℝ) (x : ℝ × ℝ) :
    radialTwist b (radialTwist a x) =
      radialTwist (fun r => a r + b r) x := by
  rw [radialTwist, radiusSquared_radialTwist, radialTwist, rotate_add]
  rfl

theorem radialTwist_neg_leftInverse (a : ℝ → ℝ) (x : ℝ × ℝ) :
    radialTwist (fun r => -a r) (radialTwist a x) = x := by
  rw [radialTwist_comp]
  have hzero : (fun r => a r + -a r) = (fun _ : ℝ => 0) := by
    funext r
    exact add_neg_cancel (a r)
  rw [hzero, radialTwist_zero]

theorem radialTwist_neg_rightInverse (a : ℝ → ℝ) (x : ℝ × ℝ) :
    radialTwist a (radialTwist (fun r => -a r) x) = x := by
  rw [radialTwist_comp]
  have hzero : (fun r => -a r + a r) = (fun _ : ℝ => 0) := by
    funext r
    exact neg_add_cancel (a r)
  rw [hzero, radialTwist_zero]

theorem radialTwist_bijective (a : ℝ → ℝ) :
    Function.Bijective (radialTwist a) := by
  exact Function.bijective_iff_has_inverse.mpr
    ⟨radialTwist (fun r => -a r), radialTwist_neg_leftInverse a,
      radialTwist_neg_rightInverse a⟩

/-- Infinitesimal vector field of the radial-twist curve with angular profile
`a`, evaluated at zero twist amplitude. -/
def radialTwistInfinitesimal (a : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-a (radiusSquared x) * x.2, a (radiusSquared x) * x.1)

theorem radialTwistInfinitesimal_orthogonal (a : ℝ → ℝ) (x : ℝ × ℝ) :
    x.1 * (radialTwistInfinitesimal a x).1 +
      x.2 * (radialTwistInfinitesimal a x).2 = 0 := by
  simp [radialTwistInfinitesimal]
  ring

def hermiteOne (x : ℝ) : ℝ := x
def hermiteTwo (x : ℝ) : ℝ := x ^ 2 - 1
def hermiteThree (x : ℝ) : ℝ := x ^ 3 - 3 * x

/-- The profile `r²-4` is chosen so that the infinitesimal twist is pure
third Gaussian chaos in dimension two. -/
def cubicTwistField (x : ℝ × ℝ) : ℝ × ℝ :=
  radialTwistInfinitesimal (fun r => r - 4) x

def pureThirdHermiteTwist (x : ℝ × ℝ) : ℝ × ℝ :=
  (-(hermiteTwo x.1 * hermiteOne x.2 + hermiteThree x.2),
    hermiteThree x.1 + hermiteOne x.1 * hermiteTwo x.2)

theorem cubicTwistField_eq_pureThirdHermiteTwist (x : ℝ × ℝ) :
    cubicTwistField x = pureThirdHermiteTwist x := by
  ext <;>
    simp [cubicTwistField, radialTwistInfinitesimal, radiusSquared,
      pureThirdHermiteTwist, hermiteOne, hermiteTwo, hermiteThree] <;>
    ring

theorem cubicTwistField_radial_orthogonal (x : ℝ × ℝ) :
    x.1 * (cubicTwistField x).1 + x.2 * (cubicTwistField x).2 = 0 := by
  exact radialTwistInfinitesimal_orthogonal _ _

/-- Algebraic determinant identity for the candidate derivative of a radial
twist. Here `h` stands for the radial derivative of the angle profile. The
analytic chain rule identifying these four entries with the actual Frechet
derivative is a separate boundary. -/
theorem radialTwist_candidateJacobian_det_one (θ h x y : ℝ) :
    (Real.cos θ - 2 * h * x * (Real.sin θ * x + Real.cos θ * y)) *
        (Real.cos θ + 2 * h * y * (Real.cos θ * x - Real.sin θ * y)) -
      (-Real.sin θ - 2 * h * y * (Real.sin θ * x + Real.cos θ * y)) *
        (Real.sin θ + 2 * h * x * (Real.cos θ * x - Real.sin θ * y)) = 1 := by
  nlinarith [Real.sin_sq_add_cos_sq θ]

end VPSP.GaussianRadialTwist

#print axioms VPSP.GaussianRadialTwist.radiusSquared_radialTwist
#print axioms VPSP.GaussianRadialTwist.radialTwist_comp
#print axioms VPSP.GaussianRadialTwist.radialTwist_bijective
#print axioms VPSP.GaussianRadialTwist.cubicTwistField_eq_pureThirdHermiteTwist
#print axioms VPSP.GaussianRadialTwist.radialTwist_candidateJacobian_det_one
