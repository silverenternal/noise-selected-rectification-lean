import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Group.Arithmetic
import Research.NoiseSelectedRectification.P1MeasurableNormalCoordinates

/-!
# Borel Gram--Schmidt normal frames in arbitrary fixed Euclidean codimension

For a fixed finite residual dimension `m`, map the canonical residual basis
through the true derivative adjoint and apply the total finite
Gram--Schmidt normalization.  The measurable argument is an explicit finite
induction over `Fin m`; no measurable QR/Cholesky selector is assumed.
-/

namespace VPSP.P1GeneralBorelOrthonormalNormalFrame

open Filter Topology
open InnerProductSpace
open VPSP.P1MeasurableNormalCoordinates

noncomputable section

/-- The residual-space Gram operator of the adjoint normal-coordinate map,
namely `Df(x) ∘ Df(x)†`. -/
def adjointNormalCoordinateGram {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (fderiv ℝ f x).comp (adjointNormalCoordinateOperator f x)

/-- The true adjoint-coordinate Gram is positive definite at every true
submersion point, in arbitrary fixed finite residual dimension.  Its
quadratic form is the squared norm of `Df(x)† y`; no matrix invertibility or
Gram--Schmidt pivot is assumed. -/
theorem adjointNormalCoordinateGram_positive_definite_of_submersion {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d))
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤)
    (y : EuclideanSpace ℝ (Fin m)) (hy : y ≠ 0) :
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

/-- The labelled raw normal-coordinate family for an arbitrary fixed finite
residual dimension. -/
def rawNormalCoordinates {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : Fin m → EuclideanSpace ℝ (Fin d) :=
  fun j => euclideanNormalCoordinateVector f x j

/-- A total, deterministic normal-frame candidate.  At singular points it is
still defined by total division, while geometric frame claims are made only
under the actual submersion hypothesis. -/
def borelOrthonormalNormalFrame {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : Fin m → EuclideanSpace ℝ (Fin d) :=
  gramSchmidtNormed ℝ (rawNormalCoordinates f x)

/-- The unnormalized Gram--Schmidt coordinate is Borel measurable.  This is
proved by well-founded induction over the finite target coordinate, expanding
the *total* singleton projection formula at every preceding coordinate. -/
theorem measurable_gramSchmidt_rawNormalCoordinates_coordinate {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f) (i : Fin m) :
    Measurable (fun x => gramSchmidt ℝ (rawNormalCoordinates f x) i) := by
  induction i using Fin.strong_induction_on with
  | h i ih =>
      have hformula :
          (fun x => gramSchmidt ℝ (rawNormalCoordinates f x) i) =
            fun x => rawNormalCoordinates f x i -
              ∑ j ∈ Finset.Iio i,
                (inner ℝ (gramSchmidt ℝ (rawNormalCoordinates f x) j)
                    (rawNormalCoordinates f x i) /
                  ‖gramSchmidt ℝ (rawNormalCoordinates f x) j‖ ^ 2) •
                  gramSchmidt ℝ (rawNormalCoordinates f x) j := by
        funext x
        rw [gramSchmidt_def]
        simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
      rw [hformula]
      have hraw : Measurable (fun x => rawNormalCoordinates f x i) := by
        change Measurable (fun x => euclideanNormalCoordinateVector f x i)
        exact measurable_euclideanNormalCoordinateVector f hf i
      refine hraw.sub (Finset.measurable_sum (Finset.Iio i) fun j hj => ?_)
      have hjlt : j < i := Finset.mem_Iio.mp hj
      have hprevious : Measurable (fun x =>
          gramSchmidt ℝ (rawNormalCoordinates f x) j) :=
        ih j hjlt
      have hinner : Measurable (fun x =>
          inner ℝ (gramSchmidt ℝ (rawNormalCoordinates f x) j)
            (rawNormalCoordinates f x i)) := by
        simpa only [Function.comp_def] using
          continuous_inner.measurable.comp (hprevious.prodMk hraw)
      exact (hinner.div (hprevious.norm.pow_const 2)).smul hprevious

/-- The normalized arbitrary-codimension frame is Borel measurable as a
finite-product-valued map.  The total inverse-norm branch is included rather
than discarded on a singular set. -/
theorem measurable_borelOrthonormalNormalFrame {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f) :
    Measurable (fun x => borelOrthonormalNormalFrame f x) := by
  apply measurable_pi_lambda
  intro i
  have hgram : Measurable (fun x => gramSchmidt ℝ (rawNormalCoordinates f x) i) :=
    measurable_gramSchmidt_rawNormalCoordinates_coordinate f hf i
  change Measurable (fun x => ‖gramSchmidt ℝ (rawNormalCoordinates f x) i‖⁻¹ •
    gramSchmidt ℝ (rawNormalCoordinates f x) i)
  exact (hgram.norm.inv).smul hgram

/-- On the true submersion locus the deterministic finite Gram--Schmidt
frame is orthonormal.  Linear independence comes from injectivity of the
actual derivative adjoint, not from a pivot or frame hypothesis. -/
theorem borelOrthonormalNormalFrame_orthonormal_of_submersion {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d))
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    Orthonormal ℝ (borelOrthonormalNormalFrame f x) := by
  have hlinear : LinearIndependent ℝ (rawNormalCoordinates f x) := by
    change LinearIndependent ℝ (fun j => euclideanNormalCoordinateVector f x j)
    exact linearIndependent_euclideanNormalCoordinateVector_of_submersion f x hsubmersion
  exact gramSchmidtNormed_orthonormal hlinear

/-- The deterministic frame has exactly the canonical derivative normal
space as span, at every point (including critical points). -/
theorem span_borelOrthonormalNormalFrame_eq_submersionNormalSpace {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    Submodule.span ℝ (Set.range (borelOrthonormalNormalFrame f x)) =
      VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x := by
  calc
    Submodule.span ℝ (Set.range (borelOrthonormalNormalFrame f x)) =
        Submodule.span ℝ (Set.range (gramSchmidt ℝ (rawNormalCoordinates f x))) :=
      span_gramSchmidtNormed_range (rawNormalCoordinates f x)
    _ = Submodule.span ℝ (Set.range (rawNormalCoordinates f x)) :=
      span_gramSchmidt ℝ (rawNormalCoordinates f x)
    _ = VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x := by
      change Submodule.span ℝ (Set.range (fun j => euclideanNormalCoordinateVector f x j)) =
        VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x
      exact span_euclideanNormalCoordinateVector_eq_submersionNormalSpace f x

/-- At an arbitrary point the nonzero members of the total Borel
Gram--Schmidt family are an orthonormal frame for the *actual* derivative
normal space.  This is the variable-rank statement needed on clean strata:
the index subtype is allowed to change with `x`, so no false global
constant-rank claim is hidden in the construction. -/
theorem active_borelOrthonormalNormalFrame_orthonormal {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    Orthonormal ℝ (fun i : {i : Fin m | borelOrthonormalNormalFrame f x i ≠ 0} =>
      borelOrthonormalNormalFrame f x i) := by
  exact gramSchmidtNormed_orthonormal' (rawNormalCoordinates f x)

/-- Removing the zero members from the total Borel family does not change
its span.  Together with the preceding theorem this gives a genuine
variable-codimension orthonormal normal frame, while retaining Borel ambient
vector fields before the rank-dependent restriction. -/
theorem span_active_borelOrthonormalNormalFrame_eq_submersionNormalSpace {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    Submodule.span ℝ
        (Set.range (fun i : {i : Fin m | borelOrthonormalNormalFrame f x i ≠ 0} =>
          borelOrthonormalNormalFrame f x i)) =
      VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x := by
  rw [← span_borelOrthonormalNormalFrame_eq_submersionNormalSpace f x]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro z ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩
  · rw [Submodule.span_le]
    rintro z ⟨i, rfl⟩
    by_cases hi : borelOrthonormalNormalFrame f x i = 0
    · rw [hi]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- The general fixed-finite-codimension result: a Borel total frame whose
restriction to each true submersion point is orthonormal and spans exactly
the canonical normal space. -/
theorem measurable_orthonormalNormalFrame_spec_of_submersion {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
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

end VPSP.P1GeneralBorelOrthonormalNormalFrame

#print axioms VPSP.P1GeneralBorelOrthonormalNormalFrame.adjointNormalCoordinateGram_positive_definite_of_submersion
#print axioms VPSP.P1GeneralBorelOrthonormalNormalFrame.measurable_gramSchmidt_rawNormalCoordinates_coordinate
#print axioms VPSP.P1GeneralBorelOrthonormalNormalFrame.measurable_borelOrthonormalNormalFrame
#print axioms VPSP.P1GeneralBorelOrthonormalNormalFrame.measurable_orthonormalNormalFrame_spec_of_submersion
#print axioms VPSP.P1GeneralBorelOrthonormalNormalFrame.active_borelOrthonormalNormalFrame_orthonormal
#print axioms VPSP.P1GeneralBorelOrthonormalNormalFrame.span_active_borelOrthonormalNormalFrame_eq_submersionNormalSpace
