import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Research.NoiseSelectedRectification.P1RectangularNormalGram

/-!
# Canonical normal restriction for finite-dimensional nonlinear submersions

For a finite-dimensional real Hilbert-space map, this module derives the
normal space as the orthogonal complement of the actual derivative kernel.
It makes no normal-frame, chart, coarea, or determinant hypothesis part of a
structure.  The normal restriction and its Gram factor are computed from the
derivative, and Mathlib's strict implicit-function theorem then supplies the
local product chart from the same rank hypothesis.

This is local differential geometry only.  It is not a nonlinear coarea or
fibre-disintegration theorem.
-/

namespace VPSP.P1FiniteDimensionalSubmersionNormal

open Filter Topology
open MeasureTheory
open VPSP.P1RectangularNormalGram

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The intrinsic normal space of a derivative: the orthogonal complement of
its tangent kernel. -/
def canonicalNormalSpace (A : E →L[ℝ] F) : Submodule ℝ E :=
  A.toLinearMap.kerᗮ

/-- Restrict the actual derivative to its intrinsic normal space. -/
def canonicalNormalRestriction (A : E →L[ℝ] F) : canonicalNormalSpace A →L[ℝ] F :=
  A.comp (canonicalNormalSpace A).subtypeL

/-- In finite dimensions, the intrinsic normal space is exactly the range of
the adjoint derivative.  This identifies the normal construction with the
usual `DF*` geometry without choosing an orthonormal frame. -/
theorem canonicalNormalSpace_eq_adjoint_range (A : E →L[ℝ] F) :
    canonicalNormalSpace A = (LinearMap.adjoint A.toLinearMap).range := by
  exact A.toLinearMap.orthogonal_ker

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A vector in the normal space which is killed by the derivative is zero.
Consequently the normal restriction is injective for every derivative; no
surjectivity assumption is needed for this half of the construction. -/
theorem canonicalNormalRestriction_injective (A : E →L[ℝ] F) :
    Function.Injective (canonicalNormalRestriction A) := by
  intro u v huv
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hvalue : A (u : E) = A (v : E) := by
    simpa [canonicalNormalRestriction, ContinuousLinearMap.comp_apply] using huv
  have hvalue' : A.toLinearMap (u : E) = A.toLinearMap (v : E) := by
    exact hvalue
  have hkernel : (u : E) - (v : E) ∈ A.toLinearMap.ker := by
    rw [LinearMap.mem_ker]
    rw [LinearMap.map_sub]
    exact sub_eq_zero.mpr hvalue'
  have hnormal : (u : E) - (v : E) ∈ canonicalNormalSpace A := by
    exact sub_mem u.property v.property
  exact Submodule.inner_right_of_mem_orthogonal hkernel hnormal

omit [FiniteDimensional ℝ F] in
/-- The rectangular normal Gram factor is positive on the canonical normal
restriction.  By the imported Gram theorem its square is the determinant of
`(A|N)^* (A|N)`, hence this is exactly the intrinsic
`sqrt(det(A^* A))` factor on normal directions. -/
theorem normalGramFactor_canonicalNormalRestriction_pos (A : E →L[ℝ] F) :
    0 < normalGramFactor (canonicalNormalRestriction A) := by
  exact normalGramFactor_pos_of_injective (canonicalNormalRestriction A)
    (canonicalNormalRestriction_injective A)

/-- Explicit square identity for the canonical normal Gram factor. -/
theorem normalGramFactor_canonicalNormalRestriction_sq (A : E →L[ℝ] F) :
    (normalGramFactor (canonicalNormalRestriction A)) ^ 2 =
      ((canonicalNormalRestriction A).adjoint ∘L canonicalNormalRestriction A).det := by
  exact normalGramFactor_sq_eq_det_adjoint_comp (canonicalNormalRestriction A)

/-- If the actual derivative is surjective, its restriction to the canonical
normal space is also surjective.  Thus the derivative gives a canonical
normal-to-residual isomorphism, without an externally supplied frame. -/
theorem canonicalNormalRestriction_range_eq_top
    (A : E →L[ℝ] F) (hsubmersion : A.toLinearMap.range = ⊤) :
    (canonicalNormalRestriction A).toLinearMap.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro y
  have hself : (A.toLinearMap ∘ₗ LinearMap.adjoint A.toLinearMap).range = ⊤ := by
    rw [LinearMap.range_self_comp_adjoint, hsubmersion]
  obtain ⟨z, hz⟩ := (LinearMap.range_eq_top.mp hself) y
  have hadjoint : LinearMap.adjoint A.toLinearMap = (A.adjoint).toLinearMap :=
    ContinuousLinearMap.adjoint_toLinearMap A
  refine ⟨⟨A.adjoint z, ?_⟩, ?_⟩
  · rw [canonicalNormalSpace_eq_adjoint_range]
    rw [hadjoint]
    exact ⟨z, rfl⟩
  · rw [hadjoint] at hz
    simpa [canonicalNormalRestriction, ContinuousLinearMap.comp_apply] using hz

/-- At a genuine submersion point the canonical normal space has exactly the
residual dimension.  This derives the square normal block from `DF` itself;
it is not an ambient-coordinate assumption. -/
theorem finrank_canonicalNormalSpace_eq_finrank_codomain
    (A : E →L[ℝ] F) (hsubmersion : A.toLinearMap.range = ⊤) :
    Module.finrank ℝ (canonicalNormalSpace A) = Module.finrank ℝ F := by
  calc
    Module.finrank ℝ (canonicalNormalSpace A) =
        Module.finrank ℝ (canonicalNormalRestriction A).toLinearMap.range :=
      (LinearMap.finrank_range_of_inj
        (canonicalNormalRestriction_injective A)).symm
    _ = Module.finrank ℝ F := by
      rw [canonicalNormalRestriction_range_eq_top A hsubmersion]
      simp

/-- The actual normal derivative at a submersion is promoted to a linear
equivalence, preserving the map rather than choosing an unrelated
equal-dimension equivalence.  Its volume factor is therefore exactly the
normal Gram factor defined above. -/
noncomputable def canonicalNormalRestrictionEquiv
    (A : E →L[ℝ] F) (hsubmersion : A.toLinearMap.range = ⊤) :
    canonicalNormalSpace A ≃ₗ[ℝ] F :=
  LinearEquiv.ofInjectiveOfFinrankEq (canonicalNormalRestriction A).toLinearMap
    (canonicalNormalRestriction_injective A)
    (finrank_canonicalNormalSpace_eq_finrank_codomain A hsubmersion)

/-- The promoted equivalence is definitionally the true restriction of the
derivative; no basis-selected surrogate has entered the normal block. -/
theorem coe_canonicalNormalRestrictionEquiv
    (A : E →L[ℝ] F) (hsubmersion : A.toLinearMap.range = ⊤) :
    (canonicalNormalRestrictionEquiv A hsubmersion).toLinearMap =
      (canonicalNormalRestriction A).toLinearMap :=
  rfl

omit [FiniteDimensional ℝ F] in
/-- The canonical normal derivative scales intrinsic Euclidean Hausdorff
measure by exactly its rectangular Gram factor.  This is the correct
`sqrt(det((DF|N)^* DF|N))` coefficient at a local clean-fibre base point;
the theorem is linear and intentionally does not claim a nonlinear coarea
disintegration. -/
theorem euclideanHausdorffMeasure_image_canonicalNormalRestriction_eq_normalGramFactor
    (A : E →L[ℝ] F) [MeasurableSpace (canonicalNormalSpace A)]
    [BorelSpace (canonicalNormalSpace A)] [MeasurableSpace F] [BorelSpace F]
    (s : Set (canonicalNormalSpace A)) :
    μHE[Module.finrank ℝ (canonicalNormalSpace A)]
        (canonicalNormalRestriction A '' s) =
      ENNReal.ofReal (normalGramFactor (canonicalNormalRestriction A)) * volume s := by
  exact euclideanHausdorffMeasure_image_eq_normalGramFactor_mul_volume
    (canonicalNormalRestriction A) s

/-- The canonical normal space of a nonlinear map at a selected point.  This
is a definition through `Df(x)`, not a frame supplied by the caller. -/
def submersionNormalSpace (f : E → F) (x : E) : Submodule ℝ E :=
  canonicalNormalSpace (fderiv ℝ f x)

/-- The actual derivative restricted to the canonical normal space of a
nonlinear map. -/
def submersionNormalRestriction (f : E → F) (x : E) :
    submersionNormalSpace f x →L[ℝ] F :=
  canonicalNormalRestriction (fderiv ℝ f x)

/-- At each finite-dimensional point, the nonlinear normal space equals the
range of the adjoint of the true derivative. -/
theorem submersionNormalSpace_eq_adjoint_range (f : E → F) (x : E) :
    submersionNormalSpace f x =
      (LinearMap.adjoint (fderiv ℝ f x).toLinearMap).range := by
  exact canonicalNormalSpace_eq_adjoint_range (fderiv ℝ f x)

omit [FiniteDimensional ℝ F] in
/-- The normal Gram factor of the true derivative is positive without any
chosen normal coordinates. -/
theorem normalGramFactor_submersionNormalRestriction_pos (f : E → F) (x : E) :
    0 < normalGramFactor (submersionNormalRestriction f x) := by
  exact normalGramFactor_canonicalNormalRestriction_pos (fderiv ℝ f x)

/-- The exact `sqrt(det(N^* N))` square identity for the normal restriction
of the true nonlinear derivative. -/
theorem normalGramFactor_submersionNormalRestriction_sq (f : E → F) (x : E) :
    (normalGramFactor (submersionNormalRestriction f x)) ^ 2 =
      ((submersionNormalRestriction f x).adjoint ∘L submersionNormalRestriction f x).det := by
  exact normalGramFactor_canonicalNormalRestriction_sq (fderiv ℝ f x)

/-- Under the submersion rank condition, the true derivative maps its
canonical normal space onto the full residual space. -/
theorem submersionNormalRestriction_range_eq_top
    (f : E → F) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    (submersionNormalRestriction f x).toLinearMap.range = ⊤ := by
  exact canonicalNormalRestriction_range_eq_top (fderiv ℝ f x) hsubmersion

/-- A local nonlinear clean-fibre chart obtained from the true derivative of
a `C¹` finite-dimensional submersion.  The target uses the actual tangent
kernel, while the canonical normal space above supplies its complementary
normal geometry. -/
noncomputable def submersionLocalProductChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    OpenPartialHomeomorph E (F × (fderiv ℝ f x).ker) :=
  (hf.hasStrictFDerivAt one_ne_zero).implicitToOpenPartialHomeomorph f
    (fderiv ℝ f x) hsubmersion

/-- The derived chart contains the selected regular point. -/
theorem mem_submersionLocalProductChart_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    x ∈ (submersionLocalProductChart f hf x hsubmersion).source := by
  unfold submersionLocalProductChart
  exact (hf.hasStrictFDerivAt one_ne_zero).mem_implicitToOpenPartialHomeomorph_source hsubmersion

/-- The first local-product coordinate is the original nonlinear residual. -/
theorem submersionLocalProductChart_fst
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    (submersionLocalProductChart f hf x hsubmersion y).fst = f y := by
  unfold submersionLocalProductChart
  exact (hf.hasStrictFDerivAt one_ne_zero).implicitToOpenPartialHomeomorph_fst hsubmersion y

/-- The selected regular point maps to its residual value and zero tangent
coordinate. -/
theorem submersionLocalProductChart_apply_base
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    submersionLocalProductChart f hf x hsubmersion x =
      (f x, (0 : (fderiv ℝ f x).ker)) := by
  unfold submersionLocalProductChart
  exact (hf.hasStrictFDerivAt one_ne_zero).implicitToOpenPartialHomeomorph_self hsubmersion

/-- On its actual local domain, the full-rank implicit chart recognizes the
original nonlinear fibre exactly: no derivative projection or surrogate
residual occurs in this statement.  This is the safe clean-stratum equality
available at a true submersion point; it is intentionally not reused for a
rank-deficient output map. -/
theorem mem_submersionLocalProductChart_originalFibre_iff
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤)
    (_hy : y ∈ (submersionLocalProductChart f hf x hsubmersion).source) :
    f y = f x ↔
      submersionLocalProductChart f hf x hsubmersion y ∈
        ({f x} ×ˢ (Set.univ : Set (fderiv ℝ f x).ker)) := by
  simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  rw [submersionLocalProductChart_fst f hf x y hsubmersion]

end

end VPSP.P1FiniteDimensionalSubmersionNormal

#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalSpace_eq_adjoint_range
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction_injective
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.normalGramFactor_canonicalNormalRestriction_pos
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.normalGramFactor_canonicalNormalRestriction_sq
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction_range_eq_top
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.finrank_canonicalNormalSpace_eq_finrank_codomain
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestrictionEquiv
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.coe_canonicalNormalRestrictionEquiv
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.euclideanHausdorffMeasure_image_canonicalNormalRestriction_eq_normalGramFactor
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace_eq_adjoint_range
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.normalGramFactor_submersionNormalRestriction_pos
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.normalGramFactor_submersionNormalRestriction_sq
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalRestriction_range_eq_top
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.mem_submersionLocalProductChart_source
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.submersionLocalProductChart_fst
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.submersionLocalProductChart_apply_base
#print axioms VPSP.P1FiniteDimensionalSubmersionNormal.mem_submersionLocalProductChart_originalFibre_iff
