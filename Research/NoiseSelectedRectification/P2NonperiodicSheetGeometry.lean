import Research.NoiseSelectedRectification.P2AffineSheetGeometry

/-!
# A nonperiodic variable-normal-scale P2-G0 calibration

The residual `F(x,y) = (1+x²)y` has the same noncompact zero sheet `y = 0`
as the affine calibration, but its actual normal derivative varies with the
tangential position.  This provides a minimal nonperiodic F-side witness for
the P2-G0 fields before any posterior coefficient, atlas budget, or coarea
law is discussed.
-/

namespace VPSP.P2NonperiodicSheetGeometry

open Set
open VPSP.P2ResidualNonescape
open VPSP.P2StrictPhysicalIncidence
open VPSP.P2StrictPhysicalIncidence.StrictPhysicalTubeAllocation
open VPSP.P2NormalResidualGeometry
open VPSP.P2NormalResidualGeometry.NormalResidualLinearization
open VPSP.P2AffineSheetGeometry

noncomputable section

/-- A nonperiodic residual whose normal scale changes along its literal zero sheet. -/
def nonperiodicSheetForward (p : ℝ × ℝ) : ℝ := (1 + p.1 ^ 2) * p.2

theorem nonperiodicSheetForward_zero_fibre (p : ℝ × ℝ) :
    nonperiodicSheetForward p = 0 ↔ p.2 = 0 := by
  unfold nonperiodicSheetForward
  constructor
  · intro hp
    have hfactor : (1 + p.1 ^ 2 : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hp).resolve_left hfactor
  · intro hp
    simp [hp]

/-- The same literal physical strip works because the varying normal scale is
never below one. -/
def nonperiodicSheetNonescape : ResidualNonescapeData (ℝ × ℝ) ℝ where
  forward := nonperiodicSheetForward
  target := 0
  allocated := affineSheetAllocation.allocated
  level := 1
  level_pos := by norm_num
  near_level_captured := by
    intro p hp
    rw [affineSheetAllocation_allocated]
    change |p.2| < 1
    have hfactor_nonneg : 0 ≤ 1 + p.1 ^ 2 := by positivity
    have hfactor_one : 1 ≤ |1 + p.1 ^ 2| := by
      rw [abs_of_nonneg hfactor_nonneg]
      nlinarith [sq_nonneg p.1]
    have habs : |1 + p.1 ^ 2| * |p.2| < 1 := by
      simpa [nonperiodicSheetForward, Real.norm_eq_abs, abs_mul] using hp
    have hle : |p.2| ≤ |1 + p.1 ^ 2| * |p.2| := by
      calc
        |p.2| = 1 * |p.2| := by ring
        _ ≤ |1 + p.1 ^ 2| * |p.2| :=
          mul_le_mul_of_nonneg_right hfactor_one (abs_nonneg p.2)
    exact hle.trans_lt habs

theorem nonperiodicSheet_cemetery_energy_gap {p : ℝ × ℝ}
    (hp : p ∈ affineSheetAllocation.cemetery) :
    1 ≤ ‖nonperiodicSheetForward p - 0‖ ^ 2 := by
  have hgap := residual_sq_lower_bound_outside nonperiodicSheetNonescape (x := p) (by
    simpa [nonperiodicSheetNonescape, StrictPhysicalTubeAllocation.cemetery] using hp)
  simpa [nonperiodicSheetNonescape, nonperiodicSheetForward] using hgap

/-- At tangential coordinate `s`, the actual normal residual is exactly
`(1+s²)v`; its normal scale is derived from that derivative and is never
replaced by a global synthetic coefficient. -/
def nonperiodicSheetNormalLinearization (s : ℝ) :
    NormalResidualLinearization (E := ℝ) (G := ℝ) where
  residual := fun v => (1 + s ^ 2) * v
  linearPart := fun v => (1 + s ^ 2) * v
  geometricRadius := 1
  normalScale := 1 + s ^ 2
  curvature := 0
  geometricRadius_pos := by norm_num
  normalScale_pos := by positivity
  curvature_nonneg := by norm_num
  linear_lower := by
    intro v
    calc
      (1 + s ^ 2) * ‖v‖ = |(1 + s ^ 2) * v| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + s ^ 2)]
      _ = ‖(1 + s ^ 2) * v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(1 + s ^ 2) * v‖ := le_rfl
  quadratic_remainder := by
    intro v
    simp

/-- The continuous-linear normal derivative of the actual residual at sheet
coordinate `s`.  The normal-scale field above is tied to this derivative. -/
def nonperiodicSheetNormalDerivative (s : ℝ) : ℝ →L[ℝ] ℝ :=
  (1 + s ^ 2) • ContinuousLinearMap.id ℝ ℝ

theorem nonperiodicSheetNormalDerivative_apply (s v : ℝ) :
    nonperiodicSheetNormalDerivative s v = (1 + s ^ 2) * v := by
  simp [nonperiodicSheetNormalDerivative]

theorem hasFDerivAt_nonperiodicSheet_normalResidual (s v : ℝ) :
    HasFDerivAt (fun w : ℝ => (1 + s ^ 2) * w)
      (nonperiodicSheetNormalDerivative s) v := by
  change HasFDerivAt ((1 + s ^ 2) • (id : ℝ → ℝ))
    ((1 + s ^ 2) • ContinuousLinearMap.id ℝ ℝ) v
  exact (hasFDerivAt_id (𝕜 := ℝ) v).const_smul (1 + s ^ 2)

theorem nonperiodicSheetNormalDerivative_injective (s : ℝ) :
    Function.Injective (nonperiodicSheetNormalDerivative s) := by
  intro u v huv
  have hpositive : 0 < 1 + s ^ 2 := by positivity
  apply mul_left_cancel₀ (ne_of_gt hpositive)
  simpa [nonperiodicSheetNormalDerivative] using huv

theorem nonperiodicSheet_normalScale_is_actualDerivativeScale (s : ℝ) :
    (nonperiodicSheetNormalLinearization s).normalScale = 1 + s ^ 2 := rfl

theorem nonperiodicSheetForward_verticalOffset (s v : ℝ) :
    nonperiodicSheetForward (s, v) - 0 = (nonperiodicSheetNormalLinearization s).residual v := by
  simp [nonperiodicSheetForward, nonperiodicSheetNormalLinearization]

theorem nonperiodicSheet_normal_lower (s : ℝ) {v : ℝ}
    (hv : ‖v‖ ≤ (nonperiodicSheetNormalLinearization s).usableRadius) :
    ((nonperiodicSheetNormalLinearization s).normalScale / 2) * ‖v‖ ≤
      ‖(nonperiodicSheetNormalLinearization s).residual v‖ :=
  (nonperiodicSheetNormalLinearization s).nonlinear_norm_lower_on_usable hv

end

end VPSP.P2NonperiodicSheetGeometry

#print axioms VPSP.P2NonperiodicSheetGeometry.nonperiodicSheetForward_zero_fibre
#print axioms VPSP.P2NonperiodicSheetGeometry.nonperiodicSheet_cemetery_energy_gap
#print axioms VPSP.P2NonperiodicSheetGeometry.hasFDerivAt_nonperiodicSheet_normalResidual
#print axioms VPSP.P2NonperiodicSheetGeometry.nonperiodicSheetNormalDerivative_injective
#print axioms VPSP.P2NonperiodicSheetGeometry.nonperiodicSheet_normal_lower
