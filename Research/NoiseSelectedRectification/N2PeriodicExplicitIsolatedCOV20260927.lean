import Research.NoiseSelectedRectification.N1PeriodicExplicitNonlinearSheetInverseDensity20260927

/-!
An explicit nonlinear COV chart for the actual periodic isolated-root branch.
The second output is the true second residual coordinate `y(y-1)`, while
the first output retains physical `x`, so the first residual coordinate is
still the exact visible function `y sin(πx)` in the new coordinates.
-/

namespace VPSP.N2PeriodicExplicitIsolatedCOV20260927

open Set Metric MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1TwoVariableTubeJacobian

noncomputable section

def isolatedCOVSource : Set (ℝ × ℝ) :=
  {z | 1 / 2 < z.2 ∧ z.2 < 3 / 2}

def isolatedCOVChart (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, z.2 * (z.2 - 1))

theorem isolatedCOVChart_residual_snd (z : ℝ × ℝ) :
    (isolatedCOVChart z).2 = (periodicMixedForward z).2 := rfl

theorem isolatedCOVSource_isOpen : IsOpen isolatedCOVSource := by
  exact (isOpen_Ioi.inter isOpen_Iio).preimage continuous_snd

theorem isolatedCOVSource_uniform_root_ball (n : ℤ) :
    Metric.ball (periodicIsolatedPoint n) (1 / 2) ⊆ isolatedCOVSource := by
  intro z hz
  have hdist : dist z (periodicIsolatedPoint n) < (1 / 2 : ℝ) := hz
  rw [Prod.dist_eq, periodicIsolatedPoint] at hdist
  have hy : dist z.2 1 < (1 / 2 : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hdist
  rw [Real.dist_eq] at hy
  have hbounds := abs_lt.mp hy
  exact ⟨by linarith, by linarith⟩

theorem isolatedCOVChart_injOn :
    Set.InjOn isolatedCOVChart isolatedCOVSource := by
  intro x hx y hy hxy
  have hfirst : x.1 = y.1 := by
    simpa [isolatedCOVChart] using congrArg (fun p : ℝ × ℝ => p.1) hxy
  have hsecond : x.2 * (x.2 - 1) = y.2 * (y.2 - 1) :=
    congrArg (fun p : ℝ × ℝ => p.2) hxy
  apply Prod.ext hfirst
  have hxlow : 1 / 2 < x.2 := hx.1
  have hylow : 1 / 2 < y.2 := hy.1
  nlinarith

theorem isolatedCOVChart_contDiff : ContDiff ℝ 1 isolatedCOVChart := by
  unfold isolatedCOVChart
  fun_prop

theorem isolatedCOVChart_hasFDerivAt (z : ℝ × ℝ) :
    HasFDerivAt isolatedCOVChart (fderiv ℝ isolatedCOVChart z) z :=
  ((isolatedCOVChart_contDiff.differentiable (by norm_num)) z).hasFDerivAt

theorem isolatedCOVChart_hasStrictFDerivAt (z : ℝ × ℝ) :
    HasStrictFDerivAt isolatedCOVChart (fderiv ℝ isolatedCOVChart z) z :=
  isolatedCOVChart_contDiff.hasStrictFDerivAt (by norm_num)

def isolatedCOVChartDerivative (z : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((2 * z.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem isolatedCOVChart_hasFDerivAt_explicit (z : ℝ × ℝ) :
    HasFDerivAt isolatedCOVChart (isolatedCOVChartDerivative z) z := by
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
  have h := hx.prodMk hnormal
  rw [hD] at h
  exact h

theorem isolatedCOVChart_fderiv_eq (z : ℝ × ℝ) :
    fderiv ℝ isolatedCOVChart z = isolatedCOVChartDerivative z :=
  (isolatedCOVChart_hasFDerivAt_explicit z).fderiv

theorem isolatedCOVChartDerivative_eq_matrix (z : ℝ × ℝ) :
    isolatedCOVChartDerivative z =
      (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
        !![1, 0; 0, 2 * z.2 - 1]).toContinuousLinearMap := by
  unfold isolatedCOVChartDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [smul_eq_mul]

theorem isolatedCOVChart_fderiv_det (z : ℝ × ℝ) :
    (fderiv ℝ isolatedCOVChart z).det = 2 * z.2 - 1 := by
  rw [isolatedCOVChart_fderiv_eq, isolatedCOVChartDerivative_eq_matrix,
    LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring

theorem isolatedCOVChart_abs_det_eq
    {z : ℝ × ℝ} (hz : z ∈ isolatedCOVSource) :
    |(fderiv ℝ isolatedCOVChart z).det| = 2 * z.2 - 1 := by
  rw [isolatedCOVChart_fderiv_det, abs_of_pos]
  linarith [hz.1]

/-- Actual square COV on any Borel subcell of the common upper strip. -/
theorem isolatedCOV_integralOn_image_eq
    (cell : Set (ℝ × ℝ)) (hcell : MeasurableSet cell)
    (hsub : cell ⊆ isolatedCOVSource) (g : ℝ × ℝ → ℝ) :
    ∫ w in isolatedCOVChart '' cell, g w =
      ∫ z in cell, |(fderiv ℝ isolatedCOVChart z).det| *
        g (isolatedCOVChart z) := by
  exact integralOn_image_eq_integralOn_abs_det_fderiv_mul
    isolatedCOVChart (fun z => fderiv ℝ isolatedCOVChart z)
    cell hcell
    (fun z _ => (isolatedCOVChart_hasFDerivAt z).hasFDerivWithinAt)
    (isolatedCOVChart_injOn.mono hsub) g

theorem isolatedCOV_integralOn_image_eq_explicit
    (cell : Set (ℝ × ℝ)) (hcell : MeasurableSet cell)
    (hsub : cell ⊆ isolatedCOVSource) (g : ℝ × ℝ → ℝ) :
    ∫ w in isolatedCOVChart '' cell, g w =
      ∫ z in cell, (2 * z.2 - 1) * g (isolatedCOVChart z) := by
  rw [isolatedCOV_integralOn_image_eq cell hcell hsub g]
  apply setIntegral_congr_fun hcell
  intro z hz
  simpa only using congrArg (fun t : ℝ => t * g (isolatedCOVChart z))
    (isolatedCOVChart_abs_det_eq (hsub hz))

/-- One fixed radius works at every isolated root of the infinite family. -/
theorem isolatedCOV_all_roots_uniform_ball_COV
    (n : ℤ) (g : ℝ × ℝ → ℝ) :
    ∫ w in isolatedCOVChart ''
        Metric.ball (periodicIsolatedPoint n) (1 / 2), g w =
      ∫ z in Metric.ball (periodicIsolatedPoint n) (1 / 2),
        |(fderiv ℝ isolatedCOVChart z).det| *
          g (isolatedCOVChart z) := by
  exact isolatedCOV_integralOn_image_eq _ Metric.isOpen_ball.measurableSet
    (isolatedCOVSource_uniform_root_ball n) g

end
end VPSP.N2PeriodicExplicitIsolatedCOV20260927

#print axioms VPSP.N2PeriodicExplicitIsolatedCOV20260927.isolatedCOV_all_roots_uniform_ball_COV
#print axioms VPSP.N2PeriodicExplicitIsolatedCOV20260927.isolatedCOVChart_fderiv_det
