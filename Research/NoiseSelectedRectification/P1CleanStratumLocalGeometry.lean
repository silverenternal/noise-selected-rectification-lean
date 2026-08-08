import Research.NoiseSelectedRectification.P1GeneralBorelOrthonormalNormalFrame
import Research.NoiseSelectedRectification.P1ProjectedFibreCompatibility
import Research.NoiseSelectedRectification.P1OrthogonalSubmersionProductChart

/-!
# Local normal geometry for a rank-selected clean stratum

At an arbitrary-rank point of a nonlinear residual, freeze the orthogonal
projection onto `range (DF x)`, use the resulting projected residual as the
submersion coordinate, and use the orthogonal tangent coordinate of that
projected residual.  This file proves that the chart's normal block is the
original derivative restricted to the original intrinsic normal space, with
only its codomain changed to the actual derivative range.  Its rectangular
Gram factor is therefore exactly preserved.

The optional original-fibre conclusion remains conditional on the explicit
local compatibility interface from `P1ProjectedFibreCompatibility`.  No
nonlinear Hausdorff coarea, disintegration, or countable-atlas theorem is
asserted.
-/

namespace VPSP.P1CleanStratumLocalGeometry

open Filter Topology Set
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1GeneralBorelOrthonormalNormalFrame
open VPSP.P1RectangularNormalGram

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The original normal derivative, expressed in the frozen actual range of
`DF(x)`.  Its domain is deliberately the original intrinsic normal space, so
the normal coefficient is directly comparable with the original residual. -/
def rankSelectedNormalRestriction (f : E → F) (x : E) :
    submersionNormalSpace f x →L[ℝ] (fderiv ℝ f x).toLinearMap.range :=
  (derivativeRangeProjection (fderiv ℝ f x)).comp (submersionNormalRestriction f x)

omit [FiniteDimensional ℝ F] in
/-- The range-selected normal restriction is exactly the codomain restriction
of the true normal derivative.  This is stronger than a pointwise norm
identity and is the determinant-level bridge used below. -/
theorem rankSelectedNormalRestriction_toLinearMap_eq_codRestrict
    (f : E → F) (x : E) :
    (rankSelectedNormalRestriction f x).toLinearMap =
      (submersionNormalRestriction f x).toLinearMap.codRestrict
        (fderiv ℝ f x).toLinearMap.range
        (fun n => LinearMap.mem_range_self (fderiv ℝ f x).toLinearMap (n : E)) := by
  apply LinearMap.ext
  intro n
  apply Subtype.ext
  change (derivativeRangeProjection (fderiv ℝ f x)
      ((fderiv ℝ f x) (n : E)) : F) = (fderiv ℝ f x) (n : E)
  rw [derivativeRangeProjection_apply_eq_rangeElement]

omit [FiniteDimensional ℝ F] in
/-- The normal block keeps the true derivative's length on every original
normal vector. -/
theorem norm_rankSelectedNormalRestriction_apply
    (f : E → F) (x : E) (n : submersionNormalSpace f x) :
    ‖rankSelectedNormalRestriction f x n‖ = ‖submersionNormalRestriction f x n‖ := by
  change ‖((derivativeRangeProjection (fderiv ℝ f x)).comp (fderiv ℝ f x)) (n : E)‖ =
    ‖(fderiv ℝ f x) (n : E)‖
  exact norm_derivativeRangeProjection_comp_apply (fderiv ℝ f x) (n : E)

omit [FiniteDimensional ℝ F] in
/-- The rectangular normal factor in the rank-selected chart is exactly the
original `sqrt(det((DF|N)^* (DF|N)))` factor. -/
theorem normalGramFactor_rankSelectedNormalRestriction_eq
    (f : E → F) (x : E) :
    normalGramFactor (rankSelectedNormalRestriction f x) =
      normalGramFactor (submersionNormalRestriction f x) := by
  unfold normalGramFactor
  rw [rankSelectedNormalRestriction_toLinearMap_eq_codRestrict]
  apply LinearMap.normDet_codRestrict

/-- The orthogonally normalized IFT chart for the rank-selected residual. Its
first coordinate is the projected residual and its second coordinate is the
orthogonal projection onto the actual projected-residual tangent kernel. -/
noncomputable def rankSelectedOrthogonalProductChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    OpenPartialHomeomorph E
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  orthogonalSubmersionLocalProductChart (derivativeRangeResidual f x)
    (contDiff_derivativeRangeResidual f hf x) x
    (derivativeRangeResidual_submersion f hf x)

/-- Its derivative is the product of the projected residual derivative and
the orthogonal tangent coordinate. -/
def rankSelectedOrthogonalProductDerivative
    (f : E → F) (_hf : ContDiff ℝ 1 f) (x : E) :
    E →L[ℝ] ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  orthogonalSubmersionChartDerivative (fderiv ℝ (derivativeRangeResidual f x) x)

omit [FiniteDimensional ℝ F] in
/-- The selected point is in the source of the rank-selected orthogonal
chart. -/
theorem mem_rankSelectedOrthogonalProductChart_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    x ∈ (rankSelectedOrthogonalProductChart f hf x).source := by
  exact mem_orthogonalSubmersionLocalProductChart_source (derivativeRangeResidual f x)
    (contDiff_derivativeRangeResidual f hf x) x
    (derivativeRangeResidual_submersion f hf x)

omit [FiniteDimensional ℝ F] in
/-- The first chart coordinate is the original residual projected to the
actual derivative range at the selected point. -/
theorem rankSelectedOrthogonalProductChart_fst
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E) :
    (rankSelectedOrthogonalProductChart f hf x z).fst =
      derivativeRangeProjection (fderiv ℝ f x) (f z) := by
  exact orthogonalSubmersionLocalProductChart_fst (derivativeRangeResidual f x)
    (contDiff_derivativeRangeResidual f hf x) x z
    (derivativeRangeResidual_submersion f hf x)

omit [FiniteDimensional ℝ F] in
/-- The second chart coordinate is the derivative-determined orthogonal
tangent coordinate of the projected residual. -/
theorem rankSelectedOrthogonalProductChart_snd
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E) :
    (rankSelectedOrthogonalProductChart f hf x z).snd =
      orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x) := by
  exact orthogonalSubmersionLocalProductChart_snd (derivativeRangeResidual f x)
    (contDiff_derivativeRangeResidual f hf x) x z
    (derivativeRangeResidual_submersion f hf x)

omit [FiniteDimensional ℝ F] in
/-- The chart product-coordinate map has the stated strict derivative at the
selected point. -/
theorem hasStrictFDerivAt_rankSelectedOrthogonalProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    HasStrictFDerivAt
      (fun z => (derivativeRangeResidual f x z,
        orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)))
      (rankSelectedOrthogonalProductDerivative f hf x) x := by
  exact hasStrictFDerivAt_orthogonalSubmersionProductCoordinate
    (derivativeRangeResidual f x) (contDiff_derivativeRangeResidual f hf x) x

/-- Transport an original normal vector into the equal projected-residual
normal space. The underlying ambient vector is unchanged. -/
def originalNormalToRankSelectedNormal
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    submersionNormalSpace f x →
      submersionNormalSpace (derivativeRangeResidual f x) x :=
  fun n => ⟨n, by
    rw [submersionNormalSpace_derivativeRangeResidual_eq f hf x]
    exact n.property⟩

omit [FiniteDimensional ℝ F] in
@[simp]
theorem coe_originalNormalToRankSelectedNormal
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (n : submersionNormalSpace f x) :
    ((originalNormalToRankSelectedNormal f hf x n :
      submersionNormalSpace (derivativeRangeResidual f x) x) : E) = n := rfl

omit [FiniteDimensional ℝ F] in
/-- On every original intrinsic normal vector, the derivative of the
orthogonal projected chart has zero tangent block and the exact range-selected
normal derivative as first block. -/
theorem rankSelectedOrthogonalProductDerivative_apply_originalNormal
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (n : submersionNormalSpace f x) :
    rankSelectedOrthogonalProductDerivative f hf x (n : E) =
      (rankSelectedNormalRestriction f x n, 0) := by
  apply Prod.ext
  · change fderiv ℝ (derivativeRangeResidual f x) x (n : E) =
      rankSelectedNormalRestriction f x n
    rw [fderiv_derivativeRangeResidual f hf x]
    rfl
  · change (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.orthogonalProjectionOnto
      (n : E) = 0
    apply (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr
    exact (originalNormalToRankSelectedNormal f hf x n).property

omit [FiniteDimensional ℝ F] in
/-- The local chart is an original-fibre chart only under the explicitly
stated compatibility condition.  This theorem keeps the missing clean-fibre
bridge visible rather than replacing `F` by its projected residual. -/
theorem mem_rankSelectedOrthogonalProductChart_originalFibre_iff_of_compatibility
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E) (u : Set E)
    (_hz_source : z ∈ (rankSelectedOrthogonalProductChart f hf x).source)
    (hz_u : z ∈ u) (hcompat : ProjectedFibreCompatibilityOn f x u) :
    z ∈ originalFibre f x ↔
      rankSelectedOrthogonalProductChart f hf x z ∈
        ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ) := by
  simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  rw [rankSelectedOrthogonalProductChart_fst f hf x z]
  constructor
  · intro hz_original
    exact originalFibre_subset_projectedFibre f x hz_original
  · exact fun hz_projected => hcompat hz_u hz_projected

omit [FiniteDimensional ℝ F] in
/-- A compact local certificate for the geometry that is actually established:
the selected point has an orthogonal IFT chart, its normal block is the true
normal restriction with codomain restricted to `range DF(x)`, and the
rectangular Gram coefficient is unchanged. -/
theorem rankSelected_localNormalGeometry_certificate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    x ∈ (rankSelectedOrthogonalProductChart f hf x).source ∧
      normalGramFactor (rankSelectedNormalRestriction f x) =
        normalGramFactor (submersionNormalRestriction f x) ∧
      ∀ n : submersionNormalSpace f x,
        rankSelectedOrthogonalProductDerivative f hf x (n : E) =
          (rankSelectedNormalRestriction f x n, 0) := by
  exact ⟨mem_rankSelectedOrthogonalProductChart_source f hf x,
    normalGramFactor_rankSelectedNormalRestriction_eq f x,
    fun n => rankSelectedOrthogonalProductDerivative_apply_originalNormal f hf x n⟩

/-- The Borel Gram--Schmidt frame can be read as vectors of the true
intrinsic normal space at arbitrary rank.  This is a pointwise use of the
measurable frame; no false continuous-frame or atlas claim is made. -/
def activeBorelNormalVector {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d))
    (i : {i : Fin m | borelOrthonormalNormalFrame f x i ≠ 0}) :
    submersionNormalSpace f x :=
  ⟨borelOrthonormalNormalFrame f x i, by
    rw [← span_active_borelOrthonormalNormalFrame_eq_submersionNormalSpace f x]
    exact Submodule.subset_span ⟨i, rfl⟩⟩

@[simp]
theorem coe_activeBorelNormalVector {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d))
    (i : {i : Fin m | borelOrthonormalNormalFrame f x i ≠ 0}) :
    ((activeBorelNormalVector f x i : submersionNormalSpace f x) :
      EuclideanSpace ℝ (Fin d)) = borelOrthonormalNormalFrame f x i := rfl

/-- Every active measurable normal-frame vector enters the orthogonal
rank-selected chart through the genuine normal block. -/
theorem rankSelectedOrthogonalProductDerivative_apply_activeBorelNormal
    {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin d))
    (i : {i : Fin m | borelOrthonormalNormalFrame f x i ≠ 0}) :
    rankSelectedOrthogonalProductDerivative f hf x (borelOrthonormalNormalFrame f x i) =
      (rankSelectedNormalRestriction f x (activeBorelNormalVector f x i), 0) := by
  simpa using rankSelectedOrthogonalProductDerivative_apply_originalNormal f hf x
    (activeBorelNormalVector f x i)

end

end VPSP.P1CleanStratumLocalGeometry

#print axioms VPSP.P1CleanStratumLocalGeometry.rankSelectedNormalRestriction_toLinearMap_eq_codRestrict
#print axioms VPSP.P1CleanStratumLocalGeometry.normalGramFactor_rankSelectedNormalRestriction_eq
#print axioms VPSP.P1CleanStratumLocalGeometry.hasStrictFDerivAt_rankSelectedOrthogonalProductCoordinate
#print axioms VPSP.P1CleanStratumLocalGeometry.rankSelectedOrthogonalProductDerivative_apply_originalNormal
#print axioms VPSP.P1CleanStratumLocalGeometry.mem_rankSelectedOrthogonalProductChart_originalFibre_iff_of_compatibility
#print axioms VPSP.P1CleanStratumLocalGeometry.rankSelected_localNormalGeometry_certificate
#print axioms VPSP.P1CleanStratumLocalGeometry.rankSelectedOrthogonalProductDerivative_apply_activeBorelNormal
