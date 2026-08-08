import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Group.Arithmetic
import Research.NoiseSelectedRectification.P1MeasurableNormalCoordinates

/-!
# Borel Gram--Schmidt normal frames in Euclidean codimension two

The fixed residual Euclidean basis is first mapped by `DF(x)†`, then processed
by the deterministic Mathlib Gram--Schmidt normalization.  The frame has a
total definition even at singular points.  Borel measurability is derived by
expanding the two finite Gram--Schmidt steps into norms, inner products and
division; orthonormality is derived only on the genuine submersion locus from
the previously proved linear independence of the adjoint-coordinate columns.
-/

namespace VPSP.P1BorelOrthonormalNormalFrame

open Filter Topology
open InnerProductSpace
open VPSP.P1MeasurableNormalCoordinates

noncomputable section

/-- The residual-space Gram operator of the adjoint normal-coordinate map:
`DF(x) ∘ DF(x)†`.  Its quadratic form is the squared norm of the associated
normal coordinate vector. -/
def adjointNormalCoordinateGram {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (fderiv ℝ f x).comp (adjointNormalCoordinateOperator f x)

/-- The adjoint-coordinate Gram is positive definite at each true
submersion point.  Positivity is derived from the already proved injectivity
of `DF(x)†`, rather than assumed as a matrix-side regularizer. -/
theorem adjointNormalCoordinateGram_positive_definite_of_submersion {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin d))
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤)
    (y : EuclideanSpace ℝ (Fin 2)) (hy : y ≠ 0) :
    0 < inner ℝ y (adjointNormalCoordinateGram f x y) := by
  have hinjective := adjointNormalCoordinateOperator_injective_of_submersion f x hsubmersion
  have hqne : adjointNormalCoordinateOperator f x y ≠ 0 := by
    intro hzero
    apply hy
    exact hinjective (hzero.trans (map_zero (adjointNormalCoordinateOperator f x)).symm)
  have hnorm : 0 < ‖adjointNormalCoordinateOperator f x y‖ :=
    norm_pos_iff.mpr hqne
  calc
    0 < ‖adjointNormalCoordinateOperator f x y‖ ^ 2 := sq_pos_of_pos hnorm
    _ = inner ℝ (adjointNormalCoordinateOperator f x y)
        (adjointNormalCoordinateOperator f x y) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ y ((fderiv ℝ f x) (adjointNormalCoordinateOperator f x y)) :=
      (fderiv ℝ f x).adjoint_inner_left (adjointNormalCoordinateOperator f x y) y
    _ = inner ℝ y (adjointNormalCoordinateGram f x y) := by
      rfl

/-- The two raw normal-coordinate columns obtained from the fixed residual
Euclidean basis. -/
def rawTwoNormalCoordinates {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin d)) : Fin 2 → EuclideanSpace ℝ (Fin d) :=
  fun j => euclideanNormalCoordinateVector f x j

/-- The deterministic, total Gram--Schmidt normalization of the two raw
normal-coordinate columns.  No orthonormality is included in the definition. -/
def borelOrthonormalNormalFrame {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin d)) : Fin 2 → EuclideanSpace ℝ (Fin d) :=
  gramSchmidtNormed ℝ (rawTwoNormalCoordinates f x)

theorem borelOrthonormalNormalFrame_zero {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    borelOrthonormalNormalFrame f x 0 =
      ‖rawTwoNormalCoordinates f x 0‖⁻¹ • rawTwoNormalCoordinates f x 0 := by
  have hgs0 : gramSchmidt ℝ (rawTwoNormalCoordinates f x) 0 =
      rawTwoNormalCoordinates f x 0 := by
    exact gramSchmidt_bot ℝ (rawTwoNormalCoordinates f x)
  unfold borelOrthonormalNormalFrame
  rw [gramSchmidtNormed, hgs0]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

theorem borelOrthonormalNormalFrame_one {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    borelOrthonormalNormalFrame f x 1 =
      ‖rawTwoNormalCoordinates f x 1 -
          (inner ℝ (rawTwoNormalCoordinates f x 0) (rawTwoNormalCoordinates f x 1) /
            ‖rawTwoNormalCoordinates f x 0‖ ^ 2) • rawTwoNormalCoordinates f x 0‖⁻¹ •
        (rawTwoNormalCoordinates f x 1 -
          (inner ℝ (rawTwoNormalCoordinates f x 0) (rawTwoNormalCoordinates f x 1) /
            ‖rawTwoNormalCoordinates f x 0‖ ^ 2) • rawTwoNormalCoordinates f x 0) := by
  classical
  have hIio : Finset.Iio (1 : Fin 2) = {0} := by decide
  have hgs0 : gramSchmidt ℝ (rawTwoNormalCoordinates f x) 0 =
      rawTwoNormalCoordinates f x 0 := by
    exact gramSchmidt_bot ℝ (rawTwoNormalCoordinates f x)
  have hgs1 : gramSchmidt ℝ (rawTwoNormalCoordinates f x) 1 =
      rawTwoNormalCoordinates f x 1 -
        (inner ℝ (rawTwoNormalCoordinates f x 0) (rawTwoNormalCoordinates f x 1) /
          ‖rawTwoNormalCoordinates f x 0‖ ^ 2) • rawTwoNormalCoordinates f x 0 := by
    rw [gramSchmidt_def, hIio]
    simp only [Finset.sum_singleton, hgs0, Submodule.starProjection_singleton]
    norm_num
  unfold borelOrthonormalNormalFrame
  rw [gramSchmidtNormed, hgs1]
  norm_num

/-- At every actual codimension-two submersion point, deterministic
Gram--Schmidt is an orthonormal normal frame.  The required independence is
derived from `DF(x)` and is not an input to the frame definition. -/
theorem borelOrthonormalNormalFrame_orthonormal_of_submersion {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin d))
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    Orthonormal ℝ (borelOrthonormalNormalFrame f x) := by
  have hlinear : LinearIndependent ℝ (rawTwoNormalCoordinates f x) := by
    change LinearIndependent ℝ (fun j => euclideanNormalCoordinateVector f x j)
    exact linearIndependent_euclideanNormalCoordinateVector_of_submersion f x hsubmersion
  exact gramSchmidtNormed_orthonormal hlinear

/-- Gram--Schmidt preserves the normal span.  Thus the orthonormal frame has
the exact canonical normal space as span; it is not merely an orthonormal
ambient pair. -/
theorem span_borelOrthonormalNormalFrame_eq_submersionNormalSpace {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    Submodule.span ℝ (Set.range (borelOrthonormalNormalFrame f x)) =
      VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x := by
  calc
    Submodule.span ℝ (Set.range (borelOrthonormalNormalFrame f x)) =
        Submodule.span ℝ (Set.range (gramSchmidt ℝ (rawTwoNormalCoordinates f x))) :=
      span_gramSchmidtNormed_range (rawTwoNormalCoordinates f x)
    _ = Submodule.span ℝ (Set.range (rawTwoNormalCoordinates f x)) :=
      span_gramSchmidt ℝ (rawTwoNormalCoordinates f x)
    _ = VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x := by
      change Submodule.span ℝ (Set.range (fun j => euclideanNormalCoordinateVector f x j)) =
        VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x
      exact span_euclideanNormalCoordinateVector_eq_submersionNormalSpace f x

/-- The first total Gram--Schmidt normal vector is Borel measurable, including
at possible singular points where the total inverse convention returns zero. -/
theorem measurable_borelOrthonormalNormalFrame_zero {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (hf : ContDiff ℝ 1 f) :
    Measurable (fun x => borelOrthonormalNormalFrame f x 0) := by
  have hraw : Measurable (fun x => rawTwoNormalCoordinates f x 0) := by
    change Measurable (fun x => euclideanNormalCoordinateVector f x 0)
    exact measurable_euclideanNormalCoordinateVector f hf (0 : Fin 2)
  have hnormalized : Measurable (fun x =>
      ‖rawTwoNormalCoordinates f x 0‖⁻¹ • rawTwoNormalCoordinates f x 0) := by
    exact (hraw.norm.inv).smul hraw
  simpa only [borelOrthonormalNormalFrame_zero] using hnormalized

/-- The second total Gram--Schmidt normal vector is Borel measurable.  Its
formula is a finite combination of Borel raw coordinates, their inner product
and total real division, so no unproved measurable QR primitive is used. -/
theorem measurable_borelOrthonormalNormalFrame_one {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (hf : ContDiff ℝ 1 f) :
    Measurable (fun x => borelOrthonormalNormalFrame f x 1) := by
  have hraw0 : Measurable (fun x => rawTwoNormalCoordinates f x 0) := by
    change Measurable (fun x => euclideanNormalCoordinateVector f x 0)
    exact measurable_euclideanNormalCoordinateVector f hf (0 : Fin 2)
  have hraw1 : Measurable (fun x => rawTwoNormalCoordinates f x 1) := by
    change Measurable (fun x => euclideanNormalCoordinateVector f x 1)
    exact measurable_euclideanNormalCoordinateVector f hf (1 : Fin 2)
  have hinner : Measurable (fun x =>
      inner ℝ (rawTwoNormalCoordinates f x 0) (rawTwoNormalCoordinates f x 1)) := by
    simpa only [Function.comp_def] using
      continuous_inner.measurable.comp (hraw0.prodMk hraw1)
  have hcoefficient : Measurable (fun x =>
      inner ℝ (rawTwoNormalCoordinates f x 0) (rawTwoNormalCoordinates f x 1) /
        ‖rawTwoNormalCoordinates f x 0‖ ^ 2) :=
    hinner.div (hraw0.norm.pow_const 2)
  have hresidual : Measurable (fun x =>
      rawTwoNormalCoordinates f x 1 -
        (inner ℝ (rawTwoNormalCoordinates f x 0) (rawTwoNormalCoordinates f x 1) /
          ‖rawTwoNormalCoordinates f x 0‖ ^ 2) • rawTwoNormalCoordinates f x 0) := by
    exact hraw1.sub (hcoefficient.smul hraw0)
  have hnormalized : Measurable (fun x =>
      ‖rawTwoNormalCoordinates f x 1 -
          (inner ℝ (rawTwoNormalCoordinates f x 0) (rawTwoNormalCoordinates f x 1) /
            ‖rawTwoNormalCoordinates f x 0‖ ^ 2) • rawTwoNormalCoordinates f x 0‖⁻¹ •
        (rawTwoNormalCoordinates f x 1 -
          (inner ℝ (rawTwoNormalCoordinates f x 0) (rawTwoNormalCoordinates f x 1) /
            ‖rawTwoNormalCoordinates f x 0‖ ^ 2) • rawTwoNormalCoordinates f x 0)) := by
    exact (hresidual.norm.inv).smul hresidual
  simpa only [borelOrthonormalNormalFrame_one] using hnormalized

/-- The complete codimension-two frame is a Borel finite-product-valued map.
This is the measurable normal-frame statement, not merely coordinatewise
measurability. -/
theorem measurable_borelOrthonormalNormalFrame {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (hf : ContDiff ℝ 1 f) :
    Measurable (fun x => borelOrthonormalNormalFrame f x) := by
  apply measurable_pi_lambda
  exact Fin.forall_fin_two.mpr ⟨
    measurable_borelOrthonormalNormalFrame_zero f hf,
    measurable_borelOrthonormalNormalFrame_one f hf⟩

/-- A packaged codimension-two normal-frame result.  The displayed frame map
is Borel on the entire ambient Euclidean domain; at every point satisfying the
actual derivative-surjectivity hypothesis it is orthonormal and spans exactly
the canonical normal space.  In particular, neither nonzero QR pivots nor a
measurable frame selector is assumed. -/
theorem measurable_orthonormalNormalFrame_spec_of_submersion {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (hf : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin d))
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    Measurable (fun y => borelOrthonormalNormalFrame f y) ∧
      Orthonormal ℝ (borelOrthonormalNormalFrame f x) ∧
        Submodule.span ℝ (Set.range (borelOrthonormalNormalFrame f x)) =
          VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x :=
  ⟨measurable_borelOrthonormalNormalFrame f hf,
    borelOrthonormalNormalFrame_orthonormal_of_submersion f x hsubmersion,
    span_borelOrthonormalNormalFrame_eq_submersionNormalSpace f x⟩

end

end VPSP.P1BorelOrthonormalNormalFrame

#print axioms VPSP.P1BorelOrthonormalNormalFrame.adjointNormalCoordinateGram_positive_definite_of_submersion
#print axioms VPSP.P1BorelOrthonormalNormalFrame.borelOrthonormalNormalFrame_orthonormal_of_submersion
#print axioms VPSP.P1BorelOrthonormalNormalFrame.span_borelOrthonormalNormalFrame_eq_submersionNormalSpace
#print axioms VPSP.P1BorelOrthonormalNormalFrame.measurable_orthonormalNormalFrame_spec_of_submersion
