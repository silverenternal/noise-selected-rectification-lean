import Research.NoiseSelectedRectification.RadialTwistMidpointPosteriorVelocity
import Research.NoiseSelectedRectification.RadialTwistCoreJacobian

/-!
# Coordinate-free midpoint caustic linearization

This file isolates the differential-geometric atom needed before any
codimension-one Gaussian tube estimate can be attempted.  At an odd-`π`
caustic point, the derivative of the complete midpoint interpolation has one
tangential zero mode and sends the radial direction into the oriented tangent
with a nonzero coefficient whenever `κ ≠ 0` and the point is nonzero.

No source branch is removed here.  In particular, these exact first-order
identities do not assert a Morse--Bott expansion, a tubular integral estimate,
or a `c⁻¹ᐟ²` denominator asymptotic.
-/

namespace VPSP.RadialTwistMidpointCausticLinearization

open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistMidpointPosteriorVelocity

noncomputable section

/-- Counterclockwise quarter-turn, used to distinguish the tangent to a
source caustic circle from its radial normal. -/
def quarterTurn (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, x.1)

/-- Euclidean scalar product in the concrete product coordinates used by the
radial-twist development. -/
def dot (x h : ℝ × ℝ) : ℝ := x.1 * h.1 + x.2 * h.2

/-- The rank-one linear map predicted by the exact midpoint derivative at an
odd-`π` caustic.  It sends `h` to `-κ ⟪x,h⟫ Jx`. -/
def causticLinearization (κ : ℝ) (x : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![κ * x.1 * x.2, κ * x.2 ^ 2;
       -(κ * x.1 ^ 2), -(κ * x.1 * x.2)]).toContinuousLinearMap

theorem causticLinearization_apply (κ : ℝ) (x h : ℝ × ℝ) :
    causticLinearization κ x h = (-κ * dot x h) • quarterTurn x := by
  ext <;>
    simp [causticLinearization, Matrix.toLin_finTwoProd_toContinuousLinearMap,
      quarterTurn, dot] <;>
    ring

/-- The complete midpoint interpolation is the straight interpolation at
time `1/2`. -/
theorem midpointInterpolation_eq_straightInterpolation (κ : ℝ) :
    midpointInterpolation κ = straightInterpolation κ (1 / 2 : ℝ) := by
  funext x
  ext <;>
    simp [midpointInterpolation, straightInterpolation] <;>
    ring

/-- At every odd-`π` caustic point, the displayed rank-one operator is the
actual Fréchet derivative of the complete midpoint interpolation. -/
theorem hasFDerivAt_midpointInterpolation_of_caustic
    {κ R : ℝ} (hR : R ∈ midpointCausticRadiusSqSet κ)
    (x : ℝ × ℝ) (hx : radiusSquared x = R) :
    HasFDerivAt (midpointInterpolation κ) (causticLinearization κ x) x := by
  rcases hR.2 with ⟨n, hn⟩
  have hsin : Real.sin (affineProfile κ (radiusSquared x)) = 0 := by
    rw [hx, hn, add_comm, Real.sin_add_int_mul_two_pi]
    exact Real.sin_pi
  have hcos : Real.cos (affineProfile κ (radiusSquared x)) = -1 := by
    rw [hx, hn]
    exact Real.cos_int_mul_two_pi_add_pi n
  rw [midpointInterpolation_eq_straightInterpolation]
  convert hasFDerivAt_straightInterpolation κ (1 / 2 : ℝ) x using 1
  ext <;>
    simp [straightInterpolationDerivative, causticLinearization,
      Matrix.toLin_finTwoProd_toContinuousLinearMap, hsin, hcos] <;>
    ring

/-- The tangent to the source caustic circle is an exact zero mode of the
midpoint derivative. -/
theorem causticLinearization_tangent (κ : ℝ) (x : ℝ × ℝ) :
    causticLinearization κ x (quarterTurn x) = 0 := by
  rw [causticLinearization_apply]
  have hdot : dot x (quarterTurn x) = 0 := by
    simp only [dot, quarterTurn]
    ring
  rw [hdot]
  simp

/-- The radial vector has the exact oriented tangential image
`-κ |x|² Jx`. -/
theorem causticLinearization_radial (κ : ℝ) (x : ℝ × ℝ) :
    causticLinearization κ x x =
      (-κ * radiusSquared x) • quarterTurn x := by
  rw [causticLinearization_apply]
  have hdot : dot x x = radiusSquared x := by
    simp only [dot, radiusSquared]
    ring
  rw [hdot]

/-- The normal mode is genuinely nondegenerate away from the origin when the
twist strength is nonzero.  This is the exact first-order hypothesis needed
by a later one-normal-dimensional tube estimate. -/
theorem causticLinearization_radial_ne_zero
    {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ × ℝ) (hx : x ≠ 0) :
    causticLinearization κ x x ≠ 0 := by
  rw [causticLinearization_radial]
  have hradius : radiusSquared x ≠ 0 := by
    intro hzero
    have hx1 : x.1 = 0 := by
      have hsquares : x.1 ^ 2 + x.2 ^ 2 = 0 := by
        simpa [radiusSquared] using hzero
      nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have hx2 : x.2 = 0 := by
      have hsquares : x.1 ^ 2 + x.2 ^ 2 = 0 := by
        simpa [radiusSquared] using hzero
      nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    apply hx
    ext <;> assumption
  have hscalar : -κ * radiusSquared x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hκ) hradius
  have hturn : quarterTurn x ≠ 0 := by
    intro hzero
    apply hx
    have h1 : -x.2 = 0 := congrArg Prod.fst hzero
    have h2 : x.1 = 0 := congrArg Prod.snd hzero
    ext <;> simp_all [quarterTurn]
  exact smul_ne_zero hscalar hturn

/-- At a nonzero caustic point, the actual midpoint derivative has a
tangential kernel and a nonvanishing radial mode. -/
theorem midpoint_caustic_tangent_zero_and_radial_ne_zero
    {κ R : ℝ} (hκ : κ ≠ 0)
    (hR : R ∈ midpointCausticRadiusSqSet κ)
    (x : ℝ × ℝ) (hxR : radiusSquared x = R) (hx : x ≠ 0) :
    HasFDerivAt (midpointInterpolation κ) (causticLinearization κ x) x ∧
      (causticLinearization κ x) (quarterTurn x) = 0 ∧
      (causticLinearization κ x) x ≠ 0 :=
  ⟨hasFDerivAt_midpointInterpolation_of_caustic hR x hxR,
    causticLinearization_tangent κ x,
    causticLinearization_radial_ne_zero hκ x hx⟩

end

end VPSP.RadialTwistMidpointCausticLinearization

#print axioms VPSP.RadialTwistMidpointCausticLinearization.hasFDerivAt_midpointInterpolation_of_caustic
#print axioms VPSP.RadialTwistMidpointCausticLinearization.causticLinearization_tangent
#print axioms VPSP.RadialTwistMidpointCausticLinearization.causticLinearization_radial
#print axioms VPSP.RadialTwistMidpointCausticLinearization.causticLinearization_radial_ne_zero
