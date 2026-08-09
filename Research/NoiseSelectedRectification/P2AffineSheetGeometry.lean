import Research.NoiseSelectedRectification.P2StrictPhysicalIncidence
import Research.NoiseSelectedRectification.P2NormalResidualGeometry

/-!
# A literal affine-sheet calibration of the P2-G0 geometry

This module is a deliberately small positive calibration of the P2-G0
F-side atoms.  The residual is the actual linear map `(x,y) ↦ y`, its unique
physical tube is the literal strip `|y| < 1`, and its normal coordinate is the
actual vertical offset.  It introduces no posterior density, coefficient
series, chart priority, or coarea premise.

Its role is not to prove P2-G3.  It proves that strict physical incidence,
near-level nonescape, and quantified normal residual geometry are jointly
nonempty requirements even before the noncompact countable assembly is added.
-/

namespace VPSP.P2AffineSheetGeometry

open MeasureTheory Set
open VPSP.P2ResidualNonescape
open VPSP.P2StrictPhysicalIncidence
open VPSP.P2StrictPhysicalIncidence.StrictPhysicalTubeAllocation
open VPSP.P2NormalResidualGeometry
open VPSP.P2NormalResidualGeometry.NormalResidualLinearization

noncomputable section

/-- The literal affine residual used by this calibration. -/
def affineSheetForward (p : ℝ × ℝ) : ℝ := p.2

/-- The physical tube is an actual open strip, not a chart-label allocation. -/
def affineSheetTube : Set (ℝ × ℝ) := {p | |p.2| < 1}

theorem measurableSet_affineSheetTube : MeasurableSet affineSheetTube := by
  change MeasurableSet ((fun p : ℝ × ℝ => |p.2|) ⁻¹' Iio 1)
  exact measurableSet_Iio.preimage (by fun_prop)

/-- A one-member strict allocation is still a literal physical allocation;
its disjointness is proved rather than supplied by a priority convention. -/
def affineSheetAllocation : StrictPhysicalTubeAllocation (ℝ × ℝ) Unit where
  tube _ := affineSheetTube
  tube_measurable _ := measurableSet_affineSheetTube
  pairwise_disjoint := by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim _ _))

theorem affineSheetAllocation_allocated : affineSheetAllocation.allocated = affineSheetTube := by
  ext p
  simp [affineSheetAllocation, StrictPhysicalTubeAllocation.allocated]

/-- The affine residual satisfies literal near-level nonescape on the same
allocated strip, with level one. -/
def affineSheetNonescape : ResidualNonescapeData (ℝ × ℝ) ℝ where
  forward := affineSheetForward
  target := 0
  allocated := affineSheetAllocation.allocated
  level := 1
  level_pos := by norm_num
  near_level_captured := by
    intro p hp
    rw [affineSheetAllocation_allocated]
    change |p.2| < 1
    simpa [affineSheetForward, Real.norm_eq_abs] using hp

theorem affineSheet_cemetery_energy_gap {p : ℝ × ℝ}
    (hp : p ∈ affineSheetAllocation.cemetery) :
    1 ≤ ‖affineSheetForward p - 0‖ ^ 2 := by
  have hgap := residual_sq_lower_bound_outside affineSheetNonescape (x := p) (by
    simpa [affineSheetNonescape, StrictPhysicalTubeAllocation.cemetery] using hp)
  simpa [affineSheetNonescape, affineSheetForward] using hgap

/-- The true residual in vertical normal coordinates is exactly its true
linear normal derivative, with zero curvature remainder. -/
def affineSheetNormalLinearization : NormalResidualLinearization (E := ℝ) (G := ℝ) where
  residual := fun v => v
  linearPart := fun v => v
  geometricRadius := 1
  normalScale := 1
  curvature := 0
  geometricRadius_pos := by norm_num
  normalScale_pos := by norm_num
  curvature_nonneg := by norm_num
  linear_lower := by
    intro v
    simp
  quadratic_remainder := by
    intro v
    simp

/-- The normal-coordinate residual is the actual affine residual after the
literal vertical offset from any point of the zero sheet. -/
theorem affineSheetForward_verticalOffset (s v : ℝ) :
    affineSheetForward (s, v) - 0 = affineSheetNormalLinearization.residual v := by
  simp [affineSheetForward, affineSheetNormalLinearization]

theorem affineSheet_normal_lower {v : ℝ}
    (hv : ‖v‖ ≤ affineSheetNormalLinearization.usableRadius) :
    (affineSheetNormalLinearization.normalScale / 2) * ‖v‖ ≤
      ‖affineSheetNormalLinearization.residual v‖ :=
  affineSheetNormalLinearization.nonlinear_norm_lower_on_usable hv

theorem affineSheet_likelihood_envelope {epsilon v : ℝ}
    (hepsilon : 0 < epsilon)
    (hv : ‖v‖ ≤ affineSheetNormalLinearization.usableRadius) :
    Real.exp (-(‖affineSheetNormalLinearization.residual v‖ ^ 2) / (2 * epsilon ^ 2)) ≤
      Real.exp (-(((affineSheetNormalLinearization.normalScale / 2) * ‖v‖) ^ 2) /
        (2 * epsilon ^ 2)) :=
  affineSheetNormalLinearization.nonlinear_gaussian_likelihood_le_on_usable hepsilon hv

end

end VPSP.P2AffineSheetGeometry

#print axioms VPSP.P2AffineSheetGeometry.affineSheet_cemetery_energy_gap
#print axioms VPSP.P2AffineSheetGeometry.affineSheet_normal_lower
#print axioms VPSP.P2AffineSheetGeometry.affineSheet_likelihood_envelope
