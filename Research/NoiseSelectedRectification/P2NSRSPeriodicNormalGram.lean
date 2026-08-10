import Research.NoiseSelectedRectification.P2NSRSPeriodicPivotCramer

/-!
# Periodic root normal-Gram calculation

This node begins the remaining live `G_q` denominator calculation in the
actual Euclidean `Plane` coordinates.  It does not identify a raw product
norm with the Euclidean norm: only the coordinate action of the literal
Fréchet derivative is computed.
-/

namespace VPSP.P2NSRSPeriodicNormalGram

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

theorem pairToPlane_smul (a : ℝ) (w : ℝ × ℝ) :
    pairToPlane (a • w) = a • pairToPlane w := by
  rw [← pairToPlaneLinear_apply, map_smul, pairToPlaneLinear_apply]

theorem periodicPlane_basis_zero_eq_pairToPlane :
    (EuclideanSpace.basisFun (Fin 2) ℝ 0 : Plane) = pairToPlane ((1 : ℝ), (0 : ℝ)) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [pairToPlane]

theorem periodicPlane_basis_one_eq_pairToPlane :
    (EuclideanSpace.basisFun (Fin 2) ℝ 1 : Plane) = pairToPlane ((0 : ℝ), (1 : ℝ)) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [pairToPlane]

/-- The actual Euclidean derivative is diagonal in the standard orthonormal
coordinates at every periodic isolated root. -/
theorem fderiv_periodicPlaneForward_apply_basis_zero (n : ℤ) :
    fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      (Real.pi * ((-1 : ℝ) ^ n)) • (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  rw [periodicPlane_basis_zero_eq_pairToPlane, fderiv_periodicPlaneForward]
  simp only [ContinuousLinearMap.comp_apply, planeToPairLinear_apply, pairToPlaneLinear_apply,
    planeToPair_pairToPlane]
  rw [periodicMixedForwardDerivative_at_isolatedPoint]
  norm_num
  rw [← pairToPlane_smul]
  congr 1
  ext <;> simp [smul_eq_mul]

theorem fderiv_periodicPlaneForward_apply_basis_one (n : ℤ) :
    fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  rw [periodicPlane_basis_one_eq_pairToPlane, fderiv_periodicPlaneForward]
  simp only [ContinuousLinearMap.comp_apply, planeToPairLinear_apply, pairToPlaneLinear_apply,
    planeToPair_pairToPlane]
  rw [periodicMixedForwardDerivative_at_isolatedPoint]
  norm_num

/-- Matrix of the actual `fderiv` in the standard orthonormal Euclidean
basis.  This is a coordinate calculation of the transported map, not a
product-norm proxy. -/
theorem periodicPlaneForward_fderiv_toMatrix_at_isolatedPoint (n : ℤ) :
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))).toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis =
      !![Real.pi * ((-1 : ℝ) ^ n), 0; 0, 1] := by
  ext i j
  simp only [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).ofLp 0 = _
    rw [fderiv_periodicPlaneForward_apply_basis_zero]
    simp
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)).ofLp 0 = _
    rw [fderiv_periodicPlaneForward_apply_basis_one]
    simp
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).ofLp 1 = _
    rw [fderiv_periodicPlaneForward_apply_basis_zero]
    simp
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)).ofLp 1 = _
    rw [fderiv_periodicPlaneForward_apply_basis_one]
    simp

/-- The ambient Euclidean normal-Gram factor of the literal derivative at a
periodic isolated root is exactly `π`.  This is deliberately an ambient
square-map calculation; the separate restriction-to-selected-normal-space
bridge is retained as its own proof obligation. -/
theorem periodicPlaneForward_fderiv_normalGramFactor_at_isolatedPoint (n : ℤ) :
    P1RectangularNormalGram.normalGramFactor
      (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))) = Real.pi := by
  unfold P1RectangularNormalGram.normalGramFactor
  rw [LinearMap.normDet_eq_norm_det_toMatrix
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))).toLinearMap
    (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ)]
  rw [periodicPlaneForward_fderiv_toMatrix_at_isolatedPoint, Matrix.det_fin_two]
  norm_num
  exact Real.pi_pos.le

/-- If the derivative-defined normal space is the full source, restricting to
that normal space changes neither the norm determinant nor the normal Gram.
The proof uses the literal isometric equivalence of a top submodule, rather
than identifying subtype coordinates by definitional equality. -/
theorem normalGramFactor_submersionNormalRestriction_eq_fderiv_of_normalSpace_eq_top
    (f : Plane → Plane) (x : Plane)
    (htop : submersionNormalSpace f x = ⊤) :
    P1RectangularNormalGram.normalGramFactor (submersionNormalRestriction f x) =
      P1RectangularNormalGram.normalGramFactor (fderiv ℝ f x) := by
  let e : submersionNormalSpace f x ≃ₗᵢ[ℝ] Plane :=
    LinearIsometryEquiv.ofTop (E := Plane) (submersionNormalSpace f x) htop
  let r := (submersionNormalRestriction f x).toLinearMap
  have hcomp : (fderiv ℝ f x).toLinearMap = r ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro u
    change (fderiv ℝ f x) u = (fderiv ℝ f x)
      (((LinearEquiv.ofTop (submersionNormalSpace f x) htop).symm u : Plane))
    rw [LinearEquiv.coe_ofTop_symm_apply]
  have hdim : Module.finrank ℝ Plane = Module.finrank ℝ (submersionNormalSpace f x) := by
    exact e.symm.toLinearEquiv.finrank_eq
  change r.normDet = (fderiv ℝ f x).toLinearMap.normDet
  calc
    r.normDet = r.normDet * e.symm.toLinearIsometry.toLinearMap.normDet := by simp
    _ = (r ∘ₗ e.symm.toLinearIsometry.toLinearMap).normDet := by
      rw [LinearMap.normDet_comp_of_finrank_eq e.symm.toLinearIsometry.toLinearMap r hdim]
    _ = (fderiv ℝ f x).toLinearMap.normDet := by
      change (r ∘ₗ e.symm.toLinearEquiv.toLinearMap).normDet = _
      rw [← hcomp]

/-- At a periodic isolated root, the genuine derivative-defined normal block
has normal Gram exactly `π`. -/
theorem periodicPlaneForward_submersionNormalGram_at_isolatedPoint (n : ℤ) :
    P1RectangularNormalGram.normalGramFactor
      (submersionNormalRestriction periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n))) = Real.pi := by
  rw [normalGramFactor_submersionNormalRestriction_eq_fderiv_of_normalSpace_eq_top
    periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))
    (periodicPlaneForward_normalSpace_eq_top_at_isolatedPoint n)]
  exact periodicPlaneForward_fderiv_normalGramFactor_at_isolatedPoint n

/-- The rank-selected normal block used by the NSR-S skeleton has the same
literal value.  The codomain range selection is transported by the existing
isometric codomain-restriction lemma, so no basis-dependent determinant is
substituted for the live block. -/
theorem periodicPlaneForward_rankSelectedNormalGram_at_isolatedPoint (n : ℤ) :
    P1RectangularNormalGram.normalGramFactor
      (rankSelectedNormalRestriction periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n))) = Real.pi := by
  rw [normalGramFactor_rankSelectedNormalRestriction_eq]
  exact periodicPlaneForward_submersionNormalGram_at_isolatedPoint n

/-- The denominator used by the literal periodic NSR-S skeleton is therefore
not merely bounded: on every isolated branch it is exactly `π`. -/
theorem periodicNSRSSkeleton_normalGram_at_isolatedPoint (n : ℤ) :
    periodicNSRSSkeleton.normalGram (pairToPlane (periodicIsolatedPoint n)) = Real.pi := by
  change P1RectangularNormalGram.normalGramFactor
    (rankSelectedNormalRestriction periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n))) = Real.pi
  exact periodicPlaneForward_rankSelectedNormalGram_at_isolatedPoint n

end

end VPSP.P2NSRSPeriodicNormalGram

#print axioms VPSP.P2NSRSPeriodicNormalGram.fderiv_periodicPlaneForward_apply_basis_zero
#print axioms VPSP.P2NSRSPeriodicNormalGram.fderiv_periodicPlaneForward_apply_basis_one
#print axioms VPSP.P2NSRSPeriodicNormalGram.periodicPlaneForward_fderiv_toMatrix_at_isolatedPoint
#print axioms VPSP.P2NSRSPeriodicNormalGram.periodicPlaneForward_fderiv_normalGramFactor_at_isolatedPoint
#print axioms VPSP.P2NSRSPeriodicNormalGram.normalGramFactor_submersionNormalRestriction_eq_fderiv_of_normalSpace_eq_top
#print axioms VPSP.P2NSRSPeriodicNormalGram.periodicPlaneForward_submersionNormalGram_at_isolatedPoint
#print axioms VPSP.P2NSRSPeriodicNormalGram.periodicPlaneForward_rankSelectedNormalGram_at_isolatedPoint
#print axioms VPSP.P2NSRSPeriodicNormalGram.periodicNSRSSkeleton_normalGram_at_isolatedPoint
