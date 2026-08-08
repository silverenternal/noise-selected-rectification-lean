import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Research.NoiseSelectedRectification.P1FiniteDimensionalSubmersionNormal

/-!
# Measurable adjoint normal coordinates for finite-dimensional submersions

For a nonlinear map `f`, the coordinate operator at `x` is the actual
adjoint derivative `Df(x)† : F → E`.  It is a frame-free construction: its
range is the canonical normal space `(ker Df(x))ᶜ`, and at a submersion point
it is injective.  Thus a fixed residual coordinate vector is sent to a
continuous (hence Borel) normal coordinate vector without choosing a normal
basis, a minor, or a chart.

The module does not claim that these coordinate vectors are orthonormal.  A
polar/orthonormalization step would require an additional measurable inverse
square-root construction and is kept outside this proved scope.
-/

namespace VPSP.P1MeasurableNormalCoordinates

open Filter Topology
open VPSP.P1FiniteDimensionalSubmersionNormal

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Frame-free normal coordinates: residual-space coordinates are pushed into
the normal space by the adjoint of the true derivative. -/
def adjointNormalCoordinateOperator (f : E → F) (x : E) : F →L[ℝ] E :=
  (fderiv ℝ f x).adjoint

/-- The adjoint coordinate operator is continuous for every `C¹` map.  This
is a construction at all points, not only after selecting a regular chart. -/
theorem continuous_adjointNormalCoordinateOperator
    (f : E → F) (hf : ContDiff ℝ 1 f) :
    Continuous (adjointNormalCoordinateOperator f) := by
  have hfderiv : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv one_ne_zero
  have hadjoint : Continuous (ContinuousLinearMap.adjoint :
      (E →L[ℝ] F) → (F →L[ℝ] E)) :=
    ContinuousLinearMap.adjoint.continuous
  exact hadjoint.comp hfderiv

/-- Each fixed residual coordinate vector yields a continuous normal vector
field, and therefore a Borel-measurable one. -/
theorem continuous_adjointNormalCoordinateVector
    (f : E → F) (hf : ContDiff ℝ 1 f) (y : F) :
    Continuous (fun x => adjointNormalCoordinateOperator f x y) := by
  exact (continuous_adjointNormalCoordinateOperator f hf).clm_apply continuous_const

theorem measurable_adjointNormalCoordinateVector
    [MeasurableSpace E] [BorelSpace E]
    (f : E → F) (hf : ContDiff ℝ 1 f) (y : F) :
    Measurable (fun x => adjointNormalCoordinateOperator f x y) :=
  (continuous_adjointNormalCoordinateVector f hf y).measurable

/-- The image of the frame-free coordinate operator is exactly the canonical
normal space of the true derivative. -/
theorem range_adjointNormalCoordinateOperator_eq_submersionNormalSpace
    (f : E → F) (x : E) :
    (adjointNormalCoordinateOperator f x).toLinearMap.range =
      submersionNormalSpace f x := by
  rw [submersionNormalSpace_eq_adjoint_range]
  simpa [adjointNormalCoordinateOperator] using
    (congrArg LinearMap.range
      (ContinuousLinearMap.adjoint_toLinearMap (fderiv ℝ f x))).symm

/-- Every adjoint-coordinate vector lies in the normal space, without any
regularity or rank assumption. -/
theorem adjointNormalCoordinateVector_mem_submersionNormalSpace
    (f : E → F) (x : E) (y : F) :
    adjointNormalCoordinateOperator f x y ∈ submersionNormalSpace f x := by
  rw [← range_adjointNormalCoordinateOperator_eq_submersionNormalSpace]
  exact ⟨y, rfl⟩

/-- Surjectivity of the true derivative makes the adjoint coordinate operator
injective.  This supplies `dim F` independent normal coordinates without
postulating a basis or an orthonormal frame. -/
theorem adjointNormalCoordinateOperator_injective_of_submersion
    (f : E → F) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    Function.Injective (adjointNormalCoordinateOperator f x) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  obtain ⟨z, hz⟩ := (LinearMap.range_eq_top.mp hsubmersion) (u - v)
  have hz' : (fderiv ℝ f x) z = u - v := by
    simpa only [ContinuousLinearMap.coe_coe] using hz
  have hadjoint :
      (fderiv ℝ f x).adjoint (u - v) =
        (fderiv ℝ f x).adjoint u - (fderiv ℝ f x).adjoint v := by
    exact (fderiv ℝ f x).adjoint.map_sub u v
  have huv' : (fderiv ℝ f x).adjoint u = (fderiv ℝ f x).adjoint v := by
    simpa [adjointNormalCoordinateOperator] using huv
  calc
    inner ℝ (u - v) (u - v) = inner ℝ ((fderiv ℝ f x) z) (u - v) := by rw [← hz']
    _ = inner ℝ z ((fderiv ℝ f x).adjoint (u - v)) := by
      exact ((fderiv ℝ f x).adjoint_inner_right z (u - v)).symm
    _ = inner ℝ z ((fderiv ℝ f x).adjoint u - (fderiv ℝ f x).adjoint v) := by
      rw [hadjoint]
    _ = 0 := by rw [huv', sub_self, inner_zero_right]

/-- On a global `C¹` submersion, every fixed residual coordinate is a
continuous family of normal vectors and the family is pointwise linearly
independent through the preceding injectivity theorem. -/
theorem measurable_normal_coordinate_family_of_global_submersion
    [MeasurableSpace E] [BorelSpace E]
    (f : E → F) (hf : ContDiff ℝ 1 f)
    (hsubmersion : ∀ x, (fderiv ℝ f x).toLinearMap.range = ⊤)
    (y : F) :
    Measurable (fun x => adjointNormalCoordinateOperator f x y) ∧
      ∀ x, Function.Injective (adjointNormalCoordinateOperator f x) := by
  exact ⟨measurable_adjointNormalCoordinateVector f hf y,
    fun x => adjointNormalCoordinateOperator_injective_of_submersion f x (hsubmersion x)⟩

/-- Explicit fixed-coordinate specialization.  The residual coordinates use
the canonical Euclidean basis, while the normal vectors remain entirely
derived from the adjoint derivative. -/
def euclideanNormalCoordinateVector {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin m) : EuclideanSpace ℝ (Fin d) :=
  adjointNormalCoordinateOperator f x (EuclideanSpace.basisFun (Fin m) ℝ j)

/-- Every labelled normal coordinate vector is continuous, hence Borel, in
the input point.  The label is the fixed residual Euclidean coordinate; no
least-minor choice or normal-frame hypothesis occurs. -/
theorem continuous_euclideanNormalCoordinateVector {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f) (j : Fin m) :
    Continuous (fun x => euclideanNormalCoordinateVector f x j) := by
  exact continuous_adjointNormalCoordinateVector f hf
    (EuclideanSpace.basisFun (Fin m) ℝ j)

theorem measurable_euclideanNormalCoordinateVector {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f) (j : Fin m) :
    Measurable (fun x => euclideanNormalCoordinateVector f x j) :=
  (continuous_euclideanNormalCoordinateVector f hf j).measurable

/-- The entire fixed-coordinate family is Borel measurable as one finite
product-valued map, not only coordinatewise. -/
theorem measurable_euclideanNormalCoordinateFamily {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f) :
    Measurable (fun x => fun j => euclideanNormalCoordinateVector f x j) := by
  exact measurable_pi_lambda _ (fun j => measurable_euclideanNormalCoordinateVector f hf j)

/-- The fixed-coordinate adjoint vectors span exactly the canonical normal
space, even at a critical point.  At a submersion point the following
linear-independence theorem upgrades this spanning family to a genuine normal
coordinate basis. -/
theorem span_euclideanNormalCoordinateVector_eq_submersionNormalSpace {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    Submodule.span ℝ (Set.range (fun j => euclideanNormalCoordinateVector f x j)) =
      submersionNormalSpace f x := by
  let Q := (adjointNormalCoordinateOperator f x).toLinearMap
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  calc
    Submodule.span ℝ (Set.range (fun j => euclideanNormalCoordinateVector f x j)) =
        Submodule.span ℝ (Set.range (Q ∘ b)) := by
          simp [Q, b, Function.comp_def, euclideanNormalCoordinateVector,
            adjointNormalCoordinateOperator]
    _ = Submodule.span ℝ (Q '' Set.range b) := by
          rw [Set.range_comp]
    _ = Submodule.map Q (Submodule.span ℝ (Set.range b)) := by
          symm
          exact LinearMap.map_span Q (Set.range b)
    _ = Submodule.map Q ⊤ := by rw [b.span_eq]
    _ = Q.range := Submodule.map_top Q
    _ = submersionNormalSpace f x := by
          simpa [Q] using range_adjointNormalCoordinateOperator_eq_submersionNormalSpace f x

/-- At a regular point the labelled Euclidean normal-coordinate vectors are
linearly independent.  Together with their range theorem, this is an
explicit measurable normal-coordinate system of the correct codimension,
although it is intentionally not asserted to be orthonormal. -/
theorem linearIndependent_euclideanNormalCoordinateVector_of_submersion {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d))
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    LinearIndependent ℝ (fun j => euclideanNormalCoordinateVector f x j) := by
  have hinjective := adjointNormalCoordinateOperator_injective_of_submersion f x hsubmersion
  have hkernel : (adjointNormalCoordinateOperator f x).toLinearMap.ker = ⊥ :=
    LinearMap.ker_eq_bot_of_injective hinjective
  have hcoordinates :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.linearIndependent.map'
      (adjointNormalCoordinateOperator f x).toLinearMap hkernel
  simpa [Function.comp_def, euclideanNormalCoordinateVector,
    adjointNormalCoordinateOperator] using hcoordinates

end

end VPSP.P1MeasurableNormalCoordinates

#print axioms VPSP.P1MeasurableNormalCoordinates.continuous_adjointNormalCoordinateOperator
#print axioms VPSP.P1MeasurableNormalCoordinates.measurable_adjointNormalCoordinateVector
#print axioms VPSP.P1MeasurableNormalCoordinates.range_adjointNormalCoordinateOperator_eq_submersionNormalSpace
#print axioms VPSP.P1MeasurableNormalCoordinates.adjointNormalCoordinateVector_mem_submersionNormalSpace
#print axioms VPSP.P1MeasurableNormalCoordinates.adjointNormalCoordinateOperator_injective_of_submersion
#print axioms VPSP.P1MeasurableNormalCoordinates.measurable_normal_coordinate_family_of_global_submersion
#print axioms VPSP.P1MeasurableNormalCoordinates.measurable_euclideanNormalCoordinateVector
#print axioms VPSP.P1MeasurableNormalCoordinates.measurable_euclideanNormalCoordinateFamily
#print axioms VPSP.P1MeasurableNormalCoordinates.span_euclideanNormalCoordinateVector_eq_submersionNormalSpace
#print axioms VPSP.P1MeasurableNormalCoordinates.linearIndependent_euclideanNormalCoordinateVector_of_submersion
