import Research.NoiseSelectedRectification.P2NSRSPivotNormalScale
import Research.NoiseSelectedRectification.P2NSRSPositiveWitnessOwnership

/-!
# Live periodic Cramer scale at the isolated branches

This node does not replace the Borel pivot construction by a convenient
coordinate minor.  It proves that, at every actual periodic isolated branch,
the *glued* scale used by the NSR-S budget selects the unique full pivot and
therefore retains its derivative lower bound on the entire transported plane.

The remaining numerical task is deliberately separate: it must bound the
entry mass of this actual full-pivot inverse uniformly in the root index.
-/

namespace VPSP.P2NSRSPeriodicPivotCramer

open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- The live glued Cramer scale has no hidden partition-of-unity loss at an
actual periodic isolated branch: the Borel partition chooses the full pivot. -/
theorem periodicIsolated_gluedCramerScale_eq_fullPivot (n : ℤ) :
    gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) =
      (1 + pivotDerivativeLeftInverseEntryMass periodicPlaneForward Finset.univ
        (pairToPlane (periodicIsolatedPoint n)))⁻¹ := by
  exact gluedPivotDerivativeCramerScale_eq_on_cell periodicPlaneForward Finset.univ
    (pairToPlane (periodicIsolatedPoint n)) (periodicIsolated_mem_normalPivotCell_univ n)

/-- The live scale controls the literal derivative on all of `Plane`, not
merely on an abstract normal subspace.  This is where full rank is connected
to the real root budget. -/
theorem periodicIsolated_gluedCramerScale_mul_norm_le_fderiv (n : ℤ) (u : Plane) :
    gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) * ‖u‖ ≤
      ‖fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) u‖ := by
  apply gluedPivotDerivativeCramerScale_mul_norm_le_fderiv_on_normal_on_cell
    periodicPlaneForward Finset.univ (pairToPlane (periodicIsolatedPoint n))
    (periodicIsolated_mem_normalPivotCell_univ n) u
  rw [periodicPlaneForward_normalSpace_eq_top_at_isolatedPoint n]
  exact Submodule.mem_top

/-- One column of the actual full-pivot Cramer inverse is uniformly bounded.
The proof uses surjectivity of the literal derivative and the selected
orthonormal frame, rather than replacing the Borel frame by a hand-picked
Jacobian basis. -/
theorem abs_periodicIsolated_fullPivot_leftInverseEntry_le_sqrt_two
    (n : ℤ) (i : {j : Fin 2 // j ∈ (Finset.univ : Finset (Fin 2))}) (k : Fin 2) :
    |pivotDerivativeLeftInverseEntry periodicPlaneForward Finset.univ i k
        (pairToPlane (periodicIsolatedPoint n))| ≤ Real.sqrt 2 := by
  let x : Plane := pairToPlane (periodicIsolatedPoint n)
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective
    (fderiv_periodicPlaneForward_injective_at_isolatedPoint n)
      (EuclideanSpace.basisFun (Fin 2) ℝ k)
  have hu' : fderiv ℝ periodicPlaneForward x u =
      EuclideanSpace.basisFun (Fin 2) ℝ k := by
    simpa [x] using hu
  have hspan : u ∈ Submodule.span ℝ
      (Set.range (pivotNormalFrame periodicPlaneForward Finset.univ x)) := by
    rw [span_periodicIsolated_fullPivotFrame_eq_top n]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hderiv_sum :
      ∑ j, c j • pivotDerivativeCoordinate periodicPlaneForward Finset.univ j x =
        EuclideanSpace.basisFun (Fin 2) ℝ k := by
    change ∑ j, c j • fderiv ℝ periodicPlaneForward x
      (pivotNormalFrame periodicPlaneForward Finset.univ x j) = _
    rw [← hu', ← hc]
    simp
  have hrec := pivotDerivativeLeftInverseMatrix_reconstruct_derivativeSum_on_cell
    periodicPlaneForward Finset.univ x (periodicIsolated_mem_normalPivotCell_univ n) c
  have hcoordinate :
      Matrix.mulVec (pivotDerivativeLeftInverseMatrix periodicPlaneForward Finset.univ x)
        (fun j => (EuclideanSpace.basisFun (Fin 2) ℝ k : Plane).ofLp j) = c := by
    rw [← hderiv_sum]
    exact hrec
  have hentry : pivotDerivativeLeftInverseEntry periodicPlaneForward Finset.univ i k x = c i := by
    have h := congrFun hcoordinate i
    simpa [Matrix.mulVec, dotProduct, pivotDerivativeLeftInverseMatrix_apply] using h
  have hlower : (Real.sqrt 2)⁻¹ * ‖u‖ ≤ ‖fderiv ℝ periodicPlaneForward x u‖ := by
    simpa [x, fderiv_periodicPlaneForward, planeToPair_pairToPlane] using
      inv_sqrt_two_norm_le_periodicPlaneDerivative_at_isolatedPoint n u
  rw [hu'] at hlower
  have hnorm_basis : ‖(EuclideanSpace.basisFun (Fin 2) ℝ k : Plane)‖ = 1 := by
    simpa using (EuclideanSpace.norm_single k (1 : ℝ))
  rw [hnorm_basis] at hlower
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hnorm_u : ‖u‖ ≤ Real.sqrt 2 := by
    calc
      ‖u‖ ≤ 1 / (Real.sqrt 2)⁻¹ :=
        (le_div_iff₀ (inv_pos.mpr hsqrt_pos)).2 (by simpa [mul_comm] using hlower)
      _ = Real.sqrt 2 := by field_simp
  rw [hentry]
  rw [← (periodicIsolated_fullPivotFrame_orthonormal n).inner_right_fintype c i]
  calc
    |inner ℝ (pivotNormalFrame periodicPlaneForward Finset.univ x i)
        (∑ j, c j • pivotNormalFrame periodicPlaneForward Finset.univ x j)| ≤
      ‖pivotNormalFrame periodicPlaneForward Finset.univ x i‖ *
        ‖∑ j, c j • pivotNormalFrame periodicPlaneForward Finset.univ x j‖ :=
      abs_real_inner_le_norm _ _
    _ = ‖∑ j, c j • pivotNormalFrame periodicPlaneForward Finset.univ x j‖ := by
      rw [(periodicIsolated_fullPivotFrame_orthonormal n).norm_eq_one]
      simp
    _ = ‖u‖ := by rw [hc]
    _ ≤ Real.sqrt 2 := hnorm_u

/-- The literal finite entry mass used by the glued Cramer scale is uniformly
bounded at all periodic isolated roots.  The constant is intentionally
conservative (`4√2`): it comes from four true matrix entries, each controlled
through the actual derivative preimage of one output coordinate. -/
theorem periodicIsolated_fullPivot_leftInverseEntryMass_le_four_sqrt_two (n : ℤ) :
    pivotDerivativeLeftInverseEntryMass periodicPlaneForward Finset.univ
      (pairToPlane (periodicIsolatedPoint n)) ≤ 4 * Real.sqrt 2 := by
  unfold pivotDerivativeLeftInverseEntryMass
  calc
    (∑ i : {j : Fin 2 // j ∈ (Finset.univ : Finset (Fin 2))}, ∑ k : Fin 2,
        |pivotDerivativeLeftInverseEntry periodicPlaneForward Finset.univ i k
          (pairToPlane (periodicIsolatedPoint n))|) ≤
      ∑ _i : {j : Fin 2 // j ∈ (Finset.univ : Finset (Fin 2))}, ∑ _k : Fin 2,
        Real.sqrt 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      exact abs_periodicIsolated_fullPivot_leftInverseEntry_le_sqrt_two n i k
    _ = 4 * Real.sqrt 2 := by norm_num; ring

/-- A uniform positive lower bound for the *glued* Cramer scale on every live
periodic isolated branch.  It is derived from the exact selected entry mass,
not attached as an external regularity constant. -/
theorem periodicIsolated_gluedCramerScale_lower (n : ℤ) :
    (1 + 4 * Real.sqrt 2)⁻¹ ≤
      gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) := by
  rw [periodicIsolated_gluedCramerScale_eq_fullPivot]
  have hmass := periodicIsolated_fullPivot_leftInverseEntryMass_le_four_sqrt_two n
  have hmass_nonneg := pivotDerivativeLeftInverseEntryMass_nonneg periodicPlaneForward Finset.univ
    (pairToPlane (periodicIsolatedPoint n))
  simpa [one_div] using one_div_le_one_div_of_le
    (show 0 < 1 + pivotDerivativeLeftInverseEntryMass periodicPlaneForward Finset.univ
      (pairToPlane (periodicIsolatedPoint n)) by linarith)
    (by linarith)

end

end VPSP.P2NSRSPeriodicPivotCramer

#print axioms VPSP.P2NSRSPeriodicPivotCramer.periodicIsolated_gluedCramerScale_eq_fullPivot
#print axioms VPSP.P2NSRSPeriodicPivotCramer.periodicIsolated_gluedCramerScale_mul_norm_le_fderiv
#print axioms VPSP.P2NSRSPeriodicPivotCramer.abs_periodicIsolated_fullPivot_leftInverseEntry_le_sqrt_two
#print axioms VPSP.P2NSRSPeriodicPivotCramer.periodicIsolated_fullPivot_leftInverseEntryMass_le_four_sqrt_two
#print axioms VPSP.P2NSRSPeriodicPivotCramer.periodicIsolated_gluedCramerScale_lower
