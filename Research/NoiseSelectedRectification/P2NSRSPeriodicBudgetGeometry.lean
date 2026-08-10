import Research.NoiseSelectedRectification.P2NSRSPeriodicBudgetReduction

/-!
# Literal Gaussian geometry for the periodic NSR-S budget

This module begins the two concrete estimates isolated by
`P2NSRSPeriodicBudgetReduction`.  It records only the part that is already
available from the Euclidean ambient: the true NSR-S Gaussian weight at the
`n`-th isolated fibre point has an integer-Gaussian tail.  No profile proxy or
product max-norm convention is used.

The remaining root-series work is deliberately still visible: it must bound
the live normal-Gram, Cramer-scale, and canonical Taylor factors by a uniform
constant before this Gaussian estimate can dominate the promoted `G_q` value.
-/

namespace VPSP.P2NSRSPeriodicBudgetGeometry

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- A coordinate of the actual Euclidean `Plane` is bounded by its Euclidean
norm.  This uses the `PiLp` norm on `EuclideanSpace`; it deliberately does
not identify the target product's max norm with the ambient norm. -/
theorem abs_planeToPair_fst_le_norm (x : Plane) : |(planeToPair x).1| ≤ ‖x‖ := by
  change ‖x.ofLp 0‖ ≤ ‖x‖
  exact PiLp.norm_apply_le _ _

/-- The genuine Gaussian factor in the live NSR-S integrand at the `n`-th
isolated branch is bounded by the corresponding integer Gaussian.  This is
an ambient-Euclidean statement, so it remains valid independently of how a
later Hausdorff/coarea bridge parametrizes the branch. -/
theorem periodicIsolated_gaussianWeight_le_integerGaussian (n : ℤ) :
    periodicNSRSSkeleton.gaussianWeight (pairToPlane (periodicIsolatedPoint n)) ≤
      Real.exp (-((n : ℝ) ^ 2) / 2) := by
  unfold NSRSFibreSkeleton.gaussianWeight
  have hcoord := abs_planeToPair_fst_le_norm (pairToPlane (periodicIsolatedPoint n))
  rw [planeToPair_pairToPlane, periodicIsolatedPoint] at hcoord
  have hcoord' : |(n : ℝ)| ≤ ‖pairToPlane (periodicIsolatedPoint n)‖ := by
    simpa [periodicIsolatedPoint] using hcoord
  have hsq_abs : |(n : ℝ)| ^ 2 ≤ ‖pairToPlane (periodicIsolatedPoint n)‖ ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hcoord'
  have hsq : (n : ℝ) ^ 2 ≤ ‖pairToPlane (periodicIsolatedPoint n)‖ ^ 2 := by
    simpa [sq_abs] using hsq_abs
  apply Real.exp_le_exp.mpr
  linarith

end

end VPSP.P2NSRSPeriodicBudgetGeometry

#print axioms VPSP.P2NSRSPeriodicBudgetGeometry.abs_planeToPair_fst_le_norm
#print axioms VPSP.P2NSRSPeriodicBudgetGeometry.periodicIsolated_gaussianWeight_le_integerGaussian
