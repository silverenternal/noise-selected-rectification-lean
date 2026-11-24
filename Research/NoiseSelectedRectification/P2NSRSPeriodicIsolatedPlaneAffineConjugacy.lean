import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedGermTransport
import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedRankSelectedAlgebra
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Plane-level affine conjugacy for periodic isolated germs

The periodic witness is stated initially in raw pair coordinates, whereas the
F-derived local charts use `Plane`.  This file transports the already proved
pair-coordinate source/output conjugacy to that ambient.  It is intentionally
an affine germ statement: translating between distinct roots is not a linear
map on the ambient source.

The result supplies the concrete ambient part of a future dependent
range/kernel-coordinate transport.  It does not identify the frozen
derivative subtypes at two roots.
-/

namespace VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicIsolatedConjugacy
open VPSP.P2NSRSPeriodicIsolatedGermTransport
open VPSP.P2NSRSPeriodicIsolatedRankSelectedAlgebra
open VPSP.P1ProjectedDerivativeRankChart

noncomputable section

/-- The actual affine source translation in the Euclidean ambient. -/
def periodicIsolatedPlaneSourceTranslation (n : ℤ) (x : Plane) : Plane :=
  pairToPlane (periodicIsolatedSourceTranslation n (planeToPair x))

/-- The actual linear output reflection in the Euclidean ambient. -/
def periodicIsolatedPlaneOutputSign (n : ℤ) (x : Plane) : Plane :=
  pairToPlane (periodicIsolatedOutputSign n (planeToPair x))

/-- The linear part of the pair-coordinate output reflection. -/
noncomputable def periodicIsolatedOutputSignLinear (n : ℤ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((((-1 : ℝ) ^ n) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The linear output reflection, transported to the Euclidean `Plane`. -/
noncomputable def periodicIsolatedPlaneOutputSignLinear (n : ℤ) : Plane →L[ℝ] Plane :=
  pairToPlaneLinear.comp
    ((periodicIsolatedOutputSignLinear n).comp planeToPairLinear)

/-- The explicit Plane coordinates are injective, with `pairToPlane` as a
two-sided inverse. -/
theorem planeToPair_injective : Function.Injective planeToPair := by
  intro x y hxy
  rw [← pairToPlane_planeToPair x, ← pairToPlane_planeToPair y, hxy]

/-- The bundled linear reflection has exactly the stated Plane action. -/
theorem periodicIsolatedPlaneOutputSignLinear_apply (n : ℤ) (x : Plane) :
    periodicIsolatedPlaneOutputSignLinear n x = periodicIsolatedPlaneOutputSign n x := by
  apply planeToPair_injective
  simp [periodicIsolatedPlaneOutputSignLinear, periodicIsolatedOutputSignLinear,
    periodicIsolatedPlaneOutputSign, ContinuousLinearMap.comp_apply,
    planeToPairLinear_apply, pairToPlaneLinear_apply, planeToPair_pairToPlane]
  rfl

/-- The output reflection is an involution in the actual Euclidean ambient. -/
theorem periodicIsolatedPlaneOutputSign_involutive (n : ℤ) :
    Function.Involutive (periodicIsolatedPlaneOutputSign n) := by
  intro x
  apply planeToPair_injective
  simp [periodicIsolatedPlaneOutputSign, planeToPair_pairToPlane]
  exact periodicIsolatedOutputSign_involutive n (planeToPair x)

/-- The bundled Plane reflection is self-inverse. -/
theorem periodicIsolatedPlaneOutputSignLinear_involutive (n : ℤ) :
    Function.Involutive (periodicIsolatedPlaneOutputSignLinear n) := by
  intro x
  rw [periodicIsolatedPlaneOutputSignLinear_apply,
    periodicIsolatedPlaneOutputSignLinear_apply]
  exact periodicIsolatedPlaneOutputSign_involutive n x

/-- The actual linear output reflection as a continuous linear equivalence.
This is the ambient linear candidate from which a range-subtype map may be
obtained after proving the derivative-range transport. -/
noncomputable def periodicIsolatedPlaneOutputSignEquiv (n : ℤ) : Plane ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofBijective (periodicIsolatedPlaneOutputSignLinear n)
    (LinearMap.ker_eq_bot.mpr (by
      intro x y hxy
      calc
        x = periodicIsolatedPlaneOutputSignLinear n
              (periodicIsolatedPlaneOutputSignLinear n x) :=
          (periodicIsolatedPlaneOutputSignLinear_involutive n x).symm
        _ = periodicIsolatedPlaneOutputSignLinear n
              (periodicIsolatedPlaneOutputSignLinear n y) := congrArg _ hxy
        _ = y := periodicIsolatedPlaneOutputSignLinear_involutive n y))
    (LinearMap.range_eq_top.mpr (by
      intro y
      exact ⟨periodicIsolatedPlaneOutputSignLinear n y,
        periodicIsolatedPlaneOutputSignLinear_involutive n y⟩))

/-- The equivalence has the previously verified concrete reflection action. -/
theorem periodicIsolatedPlaneOutputSignEquiv_apply (n : ℤ) (x : Plane) :
    periodicIsolatedPlaneOutputSignEquiv n x = periodicIsolatedPlaneOutputSign n x := by
  exact periodicIsolatedPlaneOutputSignLinear_apply n x

/-- The Plane source translation agrees exactly with its pair-coordinate
description. -/
theorem planeToPair_periodicIsolatedPlaneSourceTranslation (n : ℤ) (x : Plane) :
    planeToPair (periodicIsolatedPlaneSourceTranslation n x) =
      periodicIsolatedSourceTranslation n (planeToPair x) := by
  simp [periodicIsolatedPlaneSourceTranslation, planeToPair_pairToPlane]

/-- The Plane output reflection agrees exactly with its pair-coordinate
description. -/
theorem planeToPair_periodicIsolatedPlaneOutputSign (n : ℤ) (x : Plane) :
    planeToPair (periodicIsolatedPlaneOutputSign n x) =
      periodicIsolatedOutputSign n (planeToPair x) := by
  simp [periodicIsolatedPlaneOutputSign, planeToPair_pairToPlane]

/-- The affine Plane translation takes the zero isolated root to root `n`. -/
theorem periodicIsolatedPlaneSourceTranslation_root_zero (n : ℤ) :
    periodicIsolatedPlaneSourceTranslation n (pairToPlane (periodicIsolatedPoint 0)) =
      pairToPlane (periodicIsolatedPoint n) := by
  apply planeToPair_injective
  rw [planeToPair_periodicIsolatedPlaneSourceTranslation,
    planeToPair_pairToPlane, planeToPair_pairToPlane]
  exact periodicIsolatedSourceTranslation_root_zero n

/-- On isolated translation coordinates, the periodic forward residual has
the explicit affine Plane conjugacy. -/
theorem periodicPlaneForward_isolated_affine_conjugacy (n : ℤ) (z : ℝ × ℝ) :
    periodicPlaneForward
        (periodicIsolatedPlaneSourceTranslation n
          (pairToPlane (periodicIsolatedTubeCoordinate 0 z))) =
      periodicIsolatedPlaneOutputSign n
        (periodicPlaneForward (pairToPlane (periodicIsolatedTubeCoordinate 0 z))) := by
  apply planeToPair_injective
  simp only [planeToPair_periodicIsolatedPlaneOutputSign]
  simp only [periodicPlaneForward, planeToPair_pairToPlane]
  exact periodicMixedForward_sourceOutput_conjugacy n z

/-- The isolated-coordinate conjugacy is global on `Plane`: the root-zero
translation chart is an affine reparametrisation of every ambient point. -/
theorem periodicPlaneForward_sourceOutput_conjugacy (n : ℤ) (x : Plane) :
    periodicPlaneForward (periodicIsolatedPlaneSourceTranslation n x) =
      periodicIsolatedPlaneOutputSign n (periodicPlaneForward x) := by
  let z : ℝ × ℝ := ((planeToPair x).1, (planeToPair x).2 - 1)
  have hz : pairToPlane (periodicIsolatedTubeCoordinate 0 z) = x := by
    apply planeToPair_injective
    simp [z, periodicIsolatedTubeCoordinate, planeToPair_pairToPlane]
  rw [← hz]
  exact periodicPlaneForward_isolated_affine_conjugacy n z

/-- At isolated roots, differentiating the explicit periodic formula gives
the expected output-reflection transport of the actual Plane derivative. -/
theorem fderiv_periodicPlaneForward_isolated_output_conjugacy (n : ℤ) :
    fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) =
      (periodicIsolatedPlaneOutputSignLinear n).comp
        (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint 0)) ) := by
  apply ContinuousLinearMap.ext
  intro u
  apply planeToPair_injective
  rw [fderiv_periodicPlaneForward, fderiv_periodicPlaneForward]
  simp only [ContinuousLinearMap.comp_apply, pairToPlaneLinear_apply,
    planeToPairLinear_apply, planeToPair_pairToPlane,
    periodicIsolatedPlaneOutputSignLinear_apply]
  rw [planeToPair_periodicIsolatedPlaneOutputSign]
  rw [periodicMixedForwardDerivative_at_isolatedPoint,
    periodicMixedForwardDerivative_at_isolatedPoint]
  simp only [zpow_zero, mul_one, periodicIsolatedOutputSign]
  rw [planeToPair_pairToPlane]
  apply Prod.ext
  · ring
  · rfl

/-- The concrete output equivalence transports the actual frozen derivative
range at root zero onto the frozen derivative range at root `n`. -/
theorem periodicIsolatedPlaneOutputSignEquiv_map_fderiv_range (n : ℤ) :
    Submodule.map (periodicIsolatedPlaneOutputSignEquiv n).toLinearMap
      (fderiv ℝ periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range =
      (fderiv ℝ periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range := by
  calc
    Submodule.map (periodicIsolatedPlaneOutputSignEquiv n).toLinearMap
        (fderiv ℝ periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range =
        ((periodicIsolatedPlaneOutputSignEquiv n).toContinuousLinearMap.comp
          (fderiv ℝ periodicPlaneForward
            (pairToPlane (periodicIsolatedPoint 0)))).toLinearMap.range :=
      (LinearMap.range_comp
        (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint 0))).toLinearMap
        (periodicIsolatedPlaneOutputSignEquiv n).toLinearMap).symm
    _ = ((periodicIsolatedPlaneOutputSignLinear n).comp
          (fderiv ℝ periodicPlaneForward
            (pairToPlane (periodicIsolatedPoint 0)))).toLinearMap.range := by rfl
    _ = (fderiv ℝ periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range :=
      congrArg (fun L : Plane →L[ℝ] Plane => L.toLinearMap.range)
        (fderiv_periodicPlaneForward_isolated_output_conjugacy n).symm

/-- The output equivalence restricted to the actual derivative ranges.  This
is the normal-factor component of the sought dependent coordinate map. -/
noncomputable def periodicIsolatedPlaneOutputSignRangeEquiv (n : ℤ) :
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range
      ≃L[ℝ]
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range :=
  ContinuousLinearEquiv.ofSubmodules (periodicIsolatedPlaneOutputSignEquiv n)
    (fderiv ℝ periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range
    (fderiv ℝ periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range
    (periodicIsolatedPlaneOutputSignEquiv_map_fderiv_range n)

/-- The tangent-kernel factors at isolated roots are canonically equivalent:
both are the actual zero submodule established by the rank-selected algebra. -/
noncomputable def periodicIsolatedPlaneTangentKernelEquiv (n : ℤ) :
    (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint 0)))
      (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.ker ≃L[ℝ]
    (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)))
      (pairToPlane (periodicIsolatedPoint n))).toLinearMap.ker :=
  ContinuousLinearEquiv.ofSubmodules (ContinuousLinearEquiv.refl ℝ Plane)
    (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint 0)))
      (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.ker
    (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)))
      (pairToPlane (periodicIsolatedPoint n))).toLinearMap.ker
    (by
      rw [periodicIsolated_fderiv_derivativeRangeResidual_ker_eq_bot,
        periodicIsolated_fderiv_derivativeRangeResidual_ker_eq_bot]
      simp)

/-- The complete `WithLp 2` target equivalence assembled from the checked
normal-range and tangent-kernel factors.  This is a type-correct candidate
for `Q`; nonlinear coordinate-germ conjugacy remains a separate obligation. -/
noncomputable def periodicIsolatedRankSelectedWithLpEquiv (n : ℤ) :
    WithLp 2
      ((fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint 0)))
          (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.ker) ≃L[ℝ]
    WithLp 2
      ((fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n)))
          (pairToPlane (periodicIsolatedPoint n))).toLinearMap.ker) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint 0)))
      (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.ker).trans
    ((periodicIsolatedPlaneOutputSignRangeEquiv n).prodCongr
      (periodicIsolatedPlaneTangentKernelEquiv n) |>.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range
        (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n)))
          (pairToPlane (periodicIsolatedPoint n))).toLinearMap.ker).symm)

end
end VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy

#print axioms VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy.periodicPlaneForward_isolated_affine_conjugacy
#print axioms VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy.periodicIsolatedPlaneOutputSign_involutive
#print axioms VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy.fderiv_periodicPlaneForward_isolated_output_conjugacy
#print axioms VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy.periodicIsolatedRankSelectedWithLpEquiv
