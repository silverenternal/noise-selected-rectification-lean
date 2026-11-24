import Research.NoiseSelectedRectification.N1PeriodicActualIFTOrbitWitness20260927
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionPhysicalAllocation
import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian

/-!
An explicit nonlinear normal/tangent chart for the *actual* periodic sheet.
Its normal coordinate is the second component of the true residual,
`y (y - 1)`, and its tangent coordinate is `x`.  The common source is the
entire horizontal strip `|y| < 1/2`, so its radius does not depend on the
two-shift orbit or on Mathlib's independent strict-IFT choices.
-/

namespace VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1TwoVariableTubeJacobian
open MeasureTheory

/-- The explicit source is a translation-invariant open physical strip. -/
def nonlinearSheetSource : Set (ℝ × ℝ) :=
  {z | |z.2| < 1 / 2}

/-- Normal residual coordinate followed by physical tangent coordinate. -/
def nonlinearSheetChart (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * (z.2 - 1), z.1)

theorem nonlinearSheetChart_normal_eq_actual_residual (z : ℝ × ℝ) :
    (nonlinearSheetChart z).1 = (periodicMixedForward z).2 := rfl

theorem nonlinearSheetSource_isOpen : IsOpen nonlinearSheetSource := by
  exact isOpen_Iio.preimage (continuous_snd.abs)

theorem nonlinearSheetSource_subset_physical_tube :
    nonlinearSheetSource ⊆ periodicSheetTube := by
  intro z hz
  exact ⟨mem_univ _, mem_Icc.mpr (abs_le.mp hz.le)⟩

/-- Every centre of the infinite periodic sheet shares exactly the same
positive physical source radius. -/
theorem sheet_ball_half_subset_nonlinearSheetSource (s : ℝ) :
    Metric.ball (periodicSheetPoint s) (1 / 2) ⊆ nonlinearSheetSource := by
  intro z hz
  have hdist : dist z (periodicSheetPoint s) < (1 / 2 : ℝ) := hz
  rw [Prod.dist_eq, periodicSheetPoint] at hdist
  have hy : dist z.2 0 < (1 / 2 : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hdist
  simpa [nonlinearSheetSource, Real.dist_eq] using hy

/-- The actual nonlinear normal coordinate is strictly monotone on the
physical sheet strip. Algebraically, equal values factor into
`(y₁-y₂)(y₁+y₂-1)=0`, and the second factor cannot vanish in the strip. -/
theorem nonlinearSheetChart_injOn :
    Set.InjOn nonlinearSheetChart nonlinearSheetSource := by
  intro x hx y hy hxy
  have hnormal : x.2 * (x.2 - 1) = y.2 * (y.2 - 1) :=
    congrArg Prod.fst hxy
  have htangent : x.1 = y.1 := congrArg Prod.snd hxy
  have hxupper : x.2 < 1 / 2 := (abs_lt.mp hx).2
  have hyupper : y.2 < 1 / 2 := (abs_lt.mp hy).2
  apply Prod.ext htangent
  nlinarith

theorem nonlinearSheetChart_measurable : Measurable nonlinearSheetChart := by
  exact ((measurable_snd.mul (measurable_snd.sub measurable_const)).prodMk
    measurable_fst)

theorem nonlinearSheetChart_contDiff : ContDiff ℝ 1 nonlinearSheetChart := by
  unfold nonlinearSheetChart
  fun_prop

theorem nonlinearSheetChart_hasFDerivAt (z : ℝ × ℝ) :
    HasFDerivAt nonlinearSheetChart (fderiv ℝ nonlinearSheetChart z) z :=
  ((nonlinearSheetChart_contDiff.differentiable (by norm_num)) z).hasFDerivAt

theorem nonlinearSheetChart_hasStrictFDerivAt (z : ℝ × ℝ) :
    HasStrictFDerivAt nonlinearSheetChart
      (fderiv ℝ nonlinearSheetChart z) z := by
  exact nonlinearSheetChart_contDiff.hasStrictFDerivAt (by norm_num)

/-- The displayed derivative is an invertible swap followed by a scalar
normal rescaling whenever `|y| < 1/2`. -/
def nonlinearSheetChartDerivative (z : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((2 * z.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem nonlinearSheetChart_hasFDerivAt_explicit (z : ℝ × ℝ) :
    HasFDerivAt nonlinearSheetChart (nonlinearSheetChartDerivative z) z := by
  have hy : HasFDerivAt (fun w : ℝ × ℝ => w.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hx : HasFDerivAt (fun w : ℝ × ℝ => w.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hnormal := hy.mul (hy.sub_const 1)
  have hD : z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
      (z.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ =
      (2 * z.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [← add_smul]
    congr 1
    ring
  have h := hnormal.prodMk hx
  rw [hD] at h
  exact h

theorem nonlinearSheetChart_fderiv_eq (z : ℝ × ℝ) :
    fderiv ℝ nonlinearSheetChart z = nonlinearSheetChartDerivative z :=
  (nonlinearSheetChart_hasFDerivAt_explicit z).fderiv

theorem nonlinearSheetChartDerivative_eq_matrix (z : ℝ × ℝ) :
    nonlinearSheetChartDerivative z =
      (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
        !![0, 2 * z.2 - 1; 1, 0]).toContinuousLinearMap := by
  unfold nonlinearSheetChartDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [smul_eq_mul]

theorem nonlinearSheetChart_fderiv_det (z : ℝ × ℝ) :
    (fderiv ℝ nonlinearSheetChart z).det = 1 - 2 * z.2 := by
  rw [nonlinearSheetChart_fderiv_eq,
    nonlinearSheetChartDerivative_eq_matrix,
    LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring

theorem nonlinearSheetChart_abs_det_eq
    (z : ℝ × ℝ) (hz : z ∈ nonlinearSheetSource) :
    |(fderiv ℝ nonlinearSheetChart z).det| = 1 - 2 * z.2 := by
  rw [nonlinearSheetChart_fderiv_det, abs_of_pos]
  have hupper : z.2 < 1 / 2 := (abs_lt.mp hz).2
  linarith

/-- On a narrower strip, the genuine Jacobian has a uniform positive floor.
The radius `1/4` is still common to the entire infinite periodic orbit. -/
theorem nonlinearSheetChart_jacobian_ge_half_of_safe_height
    (z : ℝ × ℝ) (hz : |z.2| ≤ 1 / 4) :
    1 / 2 ≤ |(fderiv ℝ nonlinearSheetChart z).det| := by
  have hsource : z ∈ nonlinearSheetSource := by
    change |z.2| < 1 / 2
    linarith
  rw [nonlinearSheetChart_abs_det_eq z hsource]
  have hupper : z.2 ≤ 1 / 4 := (abs_le.mp hz).2
  linarith

/-- The actual strict-IFT derivative is nonsingular everywhere in the
uniform strip; the normal multiplier is `2y-1 < 0`. -/
theorem nonlinearSheetChart_fderiv_injective
    (z : ℝ × ℝ) (hz : z ∈ nonlinearSheetSource) :
    Function.Injective (fderiv ℝ nonlinearSheetChart z) := by
  rw [nonlinearSheetChart_fderiv_eq]
  have ha : 2 * z.2 - 1 ≠ 0 := by
    have hupper : z.2 < 1 / 2 := (abs_lt.mp hz).2
    linarith
  intro u v huv
  have hnormal : (2 * z.2 - 1) * u.2 = (2 * z.2 - 1) * v.2 := by
    simpa [nonlinearSheetChartDerivative] using congrArg Prod.fst huv
  have htangent : u.1 = v.1 := by
    simpa [nonlinearSheetChartDerivative] using congrArg Prod.snd huv
  exact Prod.ext htangent (mul_left_cancel₀ ha hnormal)

/-- Exact square COV for any measurable subcell of the uniform nonlinear
sheet source. This is the actual measure-theoretic change of variables, with
the true Fréchet Jacobian retained rather than silently set to one. -/
theorem nonlinearSheetChart_integralOn_image_eq
    (cell : Set (ℝ × ℝ)) (hcell : MeasurableSet cell)
    (hsub : cell ⊆ nonlinearSheetSource)
    (g : ℝ × ℝ → ℝ) :
    ∫ w in nonlinearSheetChart '' cell, g w =
      ∫ z in cell,
        |(fderiv ℝ nonlinearSheetChart z).det| *
          g (nonlinearSheetChart z) := by
  exact integralOn_image_eq_integralOn_abs_det_fderiv_mul
    nonlinearSheetChart (fun z => fderiv ℝ nonlinearSheetChart z)
    cell hcell
    (fun z _ => (nonlinearSheetChart_hasFDerivAt z).hasFDerivWithinAt)
    (nonlinearSheetChart_injOn.mono hsub) g

/-- The same COV identity with its actual scalar Jacobian exposed. -/
theorem nonlinearSheetChart_integralOn_image_eq_explicit
    (cell : Set (ℝ × ℝ)) (hcell : MeasurableSet cell)
    (hsub : cell ⊆ nonlinearSheetSource)
    (g : ℝ × ℝ → ℝ) :
    ∫ w in nonlinearSheetChart '' cell, g w =
      ∫ z in cell, (1 - 2 * z.2) * g (nonlinearSheetChart z) := by
  rw [nonlinearSheetChart_integralOn_image_eq cell hcell hsub g]
  apply setIntegral_congr_fun hcell
  intro z hz
  simpa only using congrArg (fun t : ℝ => t * g (nonlinearSheetChart z))
    (nonlinearSheetChart_abs_det_eq z (hsub hz))

/-- In particular, the same actual COV identity works on a fixed radius
`1/2` ball at every centre in the full infinite two-shift orbit. -/
theorem nonlinearSheetChart_orbit_ball_COV (s : ℝ) (k : ℤ)
    (g : ℝ × ℝ → ℝ) :
    ∫ w in nonlinearSheetChart ''
        Metric.ball (periodicSheetPoint (s + 2 * (k : ℝ))) (1 / 2), g w =
      ∫ z in Metric.ball (periodicSheetPoint (s + 2 * (k : ℝ))) (1 / 2),
        |(fderiv ℝ nonlinearSheetChart z).det| *
          g (nonlinearSheetChart z) := by
  exact nonlinearSheetChart_integralOn_image_eq _ Metric.isOpen_ball.measurableSet
    (sheet_ball_half_subset_nonlinearSheetSource _) g

theorem nonlinearSheetChart_two_shift (k : ℤ) (z : ℝ × ℝ) :
    nonlinearSheetChart (z.1 + 2 * (k : ℝ), z.2) =
      ((nonlinearSheetChart z).1, (nonlinearSheetChart z).2 + 2 * (k : ℝ)) := rfl

theorem nonlinearSheetSource_two_shift_iff (k : ℤ) (z : ℝ × ℝ) :
    (z.1 + 2 * (k : ℝ), z.2) ∈ nonlinearSheetSource ↔
      z ∈ nonlinearSheetSource := Iff.rfl

/-- A concrete infinite-orbit COV geometry certificate for the genuine
nonlinear residual normal coordinate. The certificate includes a uniform
source ball, ownership by the physical sheet tube, injectivity, and
measurability for *every* two-shift. The integral change-of-variables
identity is a separate downstream interface. -/
theorem actual_nonlinear_sheet_infinite_orbit_COV_geometry (s : ℝ) :
    ∀ k : ℤ,
      Metric.ball (periodicSheetPoint (s + 2 * (k : ℝ))) (1 / 2) ⊆
        nonlinearSheetSource ∧
      nonlinearSheetSource ⊆ periodicSheetTube ∧
      Set.InjOn nonlinearSheetChart nonlinearSheetSource ∧
      Measurable nonlinearSheetChart ∧
      (∀ z : ℝ × ℝ, (nonlinearSheetChart z).1 = (periodicMixedForward z).2) := by
  intro k
  exact ⟨sheet_ball_half_subset_nonlinearSheetSource _,
    nonlinearSheetSource_subset_physical_tube,
    nonlinearSheetChart_injOn, nonlinearSheetChart_measurable,
    nonlinearSheetChart_normal_eq_actual_residual⟩

end VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927

#print axioms VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927.nonlinearSheetChart_injOn
#print axioms VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927.nonlinearSheetChart_fderiv_det
#print axioms VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927.actual_nonlinear_sheet_infinite_orbit_COV_geometry
#print axioms VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927.nonlinearSheetChart_orbit_ball_COV
