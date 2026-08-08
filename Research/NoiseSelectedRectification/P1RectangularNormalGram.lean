import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Rectangular normal Gram factors for P1

The proposed P1 theorem uses `sqrt(det(A* A))` for a normal derivative
`A : R^r -> R^m`, which is generally rectangular.  A square ambient-chart
determinant is not a substitute.  Mathlib's `LinearMap.normDet` is precisely
this rectangular volume factor, so this module fixes the notation and proves
the properties a P1 coarea bridge must use.

This is intentionally *not* a coarea theorem.  It identifies the correct
linear factor and its nondegeneracy condition; a later nonlinear normal-bundle
argument must still show that the likelihood and Hausdorff/tube measures use
this factor in the required way.
-/

namespace VPSP.P1RectangularNormalGram

open LinearMap
open MeasureTheory
open scoped BigOperators

noncomputable section

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The P1 normal Gram factor for a possibly rectangular normal derivative.
It is the nonnegative volume factor, not an ambient chart determinant. -/
def normalGramFactor (A : U →L[ℝ] V) : ℝ := A.toLinearMap.normDet

/-- The ordered spectral scales of a rectangular normal derivative.  These
are the only scales whose product may be identified with the Gram factor;
an arbitrary collection of lower bounds is not interchangeable with them. -/
def normalSingularScale (A : U →L[ℝ] V) (i : ℕ) : ℝ :=
  A.toLinearMap.singularValues i

omit [FiniteDimensional ℝ V] in
theorem normalGramFactor_nonneg (A : U →L[ℝ] V) :
    0 ≤ normalGramFactor A := by
  exact LinearMap.normDet_nonneg A.toLinearMap

/-- The factor squared is exactly the determinant of the normal Gram
operator `A* A`.  This is the coordinate-free form of
`det(Aᵀ A)^(1/2)` used in the P1 statement. -/
theorem normalGramFactor_sq_eq_det_adjoint_comp (A : U →L[ℝ] V) :
    (normalGramFactor A) ^ 2 = (A.adjoint ∘L A).det := by
  simpa [normalGramFactor] using A.normDet_sq

/-- The factor is the product of the normal singular values.  This makes the
link to the lower-normal-scale fields in the P1 tube geometry explicit: a
future quantitative coarea estimate must control this product, rather than an
unrelated ambient determinant. -/
theorem normalGramFactor_eq_prod_singularValues (A : U →L[ℝ] V) :
    normalGramFactor A = ∏ i ∈ Finset.range (Module.finrank ℝ U),
      A.toLinearMap.singularValues i := by
  simpa [normalGramFactor] using A.toLinearMap.normDet_eq_prod_singularValues

/-- The exact bridge from a selected normal-coordinate scale list to the
rectangular Gram factor.  A future normal-frame construction must establish
this equality for its coordinates before it can substitute the local tube
product into a coarea coefficient. -/
theorem normalGramFactor_eq_prod_normalSingularScale (A : U →L[ℝ] V) :
    normalGramFactor A = ∏ i ∈ Finset.range (Module.finrank ℝ U),
      normalSingularScale A i := by
  simpa [normalSingularScale] using normalGramFactor_eq_prod_singularValues A

/-- A coordinate-scale list has the Gram-product interpretation exactly when
it is certified to be the singular-scale list of the rectangular derivative.
This is the precise interface needed by the spectral tube budget: it avoids
silently identifying arbitrary normal lower bounds with `sqrt(det(A* A))`. -/
theorem normalGramFactor_eq_prod_coordinateScales_of_eq_normalSingularScale
    (A : U →L[ℝ] V) (a : Fin (Module.finrank ℝ U) → ℝ)
    (hscale : ∀ i, a i = normalSingularScale A i) :
    normalGramFactor A = ∏ i, a i := by
  calc
    normalGramFactor A = ∏ i ∈ Finset.range (Module.finrank ℝ U),
        normalSingularScale A i := normalGramFactor_eq_prod_normalSingularScale A
    _ = ∏ i : Fin (Module.finrank ℝ U), normalSingularScale A i := by
      symm
      simpa using Fin.prod_univ_eq_prod_range
        (fun i => normalSingularScale A i) (Module.finrank ℝ U)
    _ = ∏ i, a i := by
      apply Finset.prod_congr rfl
      intro i _
      exact (hscale i).symm

omit [FiniteDimensional ℝ V] in
/-- A normal Gram factor is strictly positive precisely under injectivity of
the normal derivative.  Thus a future clean-stratum hypothesis can state
normal nondegeneracy without falsely requiring a square derivative. -/
theorem normalGramFactor_pos_of_injective (A : U →L[ℝ] V)
    (hinjective : Function.Injective A) :
    0 < normalGramFactor A := by
  have hne : A.toLinearMap.normDet ≠ 0 :=
    (A.toLinearMap.normDet_ne_zero_tfae.out 4 0).mp hinjective
  exact (normalGramFactor_nonneg A).lt_of_ne hne.symm

/-- In the square case the P1 Gram factor reduces to the absolute ordinary
determinant, so the old chart formulas are recovered as a special case rather
than being used as a proxy for the rectangular setting. -/
theorem normalGramFactor_eq_abs_det_square (A : U →L[ℝ] U) :
    normalGramFactor A = |A.det| := by
  simpa [normalGramFactor, Real.norm_eq_abs] using
    LinearMap.normDet_eq_norm_det A.toLinearMap

omit [FiniteDimensional ℝ V] in
/-- The rectangular factor has the expected geometric meaning already at the
linear level: Euclidean Hausdorff measure in the domain dimension scales by
`sqrt(det(A* A))`.  This is the exact linear area formula needed by the P1
normal-bundle argument; it is deliberately not asserted for a nonlinear map
without a separately proved coarea/area theorem. -/
theorem euclideanHausdorffMeasure_image_eq_normalGramFactor_mul_volume
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
    (A : U →L[ℝ] V) (s : Set U) :
    μHE[Module.finrank ℝ U] (A '' s) = ENNReal.ofReal (normalGramFactor A) * volume s := by
  simpa [normalGramFactor] using
    A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s

end

end VPSP.P1RectangularNormalGram

#print axioms VPSP.P1RectangularNormalGram.normalGramFactor_sq_eq_det_adjoint_comp
#print axioms VPSP.P1RectangularNormalGram.normalGramFactor_eq_prod_singularValues
#print axioms VPSP.P1RectangularNormalGram.normalGramFactor_eq_prod_normalSingularScale
#print axioms VPSP.P1RectangularNormalGram.normalGramFactor_eq_prod_coordinateScales_of_eq_normalSingularScale
#print axioms VPSP.P1RectangularNormalGram.normalGramFactor_pos_of_injective
#print axioms VPSP.P1RectangularNormalGram.normalGramFactor_eq_abs_det_square
#print axioms VPSP.P1RectangularNormalGram.euclideanHausdorffMeasure_image_eq_normalGramFactor_mul_volume
