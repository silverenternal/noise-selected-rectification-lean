import Research.NoiseSelectedRectification.P2NSRSFrozenAdjointGram
import Research.NoiseSelectedRectification.P2NSRSFixedNormalGram

/-!
# Explicit Gram-inverse projection for frozen residuals

This module replaces the inadmissible shortcut "choose a continuous normal
frame" by the fixed-codomain formula

`B† (B B†)⁻¹ B`.

For a surjective finite-dimensional residual derivative `B`, `B B†` is a
unit in the endomorphism algebra of the fixed residual space.  Its ring
inverse is therefore continuous at the selected cell centre.  The remaining
theorem needed for N1 is to identify this formula with the live normal
orthogonal projection; this file first certifies the algebraic and
topological atoms without adding a pseudoinverse axiom.
-/

namespace VPSP.P2NSRSFrozenGramProjection

open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSInverseProductOwnership
open VPSP.P2NSRSFrozenSliceKernel
open VPSP.P2NSRSFixedNormalGram

noncomputable section

/-- The positive fixed-codomain residual Gram endomorphism. -/
def frozenResidualGram
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) : G →L[ℝ] G :=
  B ∘L B.adjoint

/-- The explicit finite-dimensional normal projector associated with a
surjective residual derivative.  `Ring.inverse` is intentional: at a unit it
is the genuine inverse, while its continuity at that unit is supplied below.
No Moore--Penrose operator is postulated. -/
def frozenResidualKernelProjector
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) : E →L[ℝ] E :=
  B.adjoint ∘L (Ring.inverse (frozenResidualGram B)) ∘L B

/-- The base-to-live normal projection viewed in the common ambient space.
This fixed-codomain representative is what permits an operator-norm modulus
without pretending that the live normal subtypes themselves form a fixed
bundle. -/
def ambientBaseToLiveNormalProjection
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x →L[ℝ] E :=
  (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).subtypeL.comp
    (baseToLiveNormalProjection f x z)

/-- The ambient representative is exactly the live star projection restricted
to the fixed base normal space. -/
theorem ambientBaseToLiveNormalProjection_eq_live_starProjection_comp
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    ambientBaseToLiveNormalProjection f x z =
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).starProjection.comp
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x).subtypeL := by
  rfl

/-- Embedding the live-normal codomain back into the ambient Euclidean space
does not change the projection volume.  The equality is dimension-aware and
uses the rank-stability certificate explicitly. -/
theorem normalGramFactor_ambientBaseToLiveNormalProjection_eq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hrange : Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range =
      Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range) :
    VPSP.P1RectangularNormalGram.normalGramFactor
      (ambientBaseToLiveNormalProjection f x z) =
        VPSP.P1RectangularNormalGram.normalGramFactor
          (baseToLiveNormalProjection f x z) := by
  change (((VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).subtypeL.toLinearMap.comp
      (baseToLiveNormalProjection f x z).toLinearMap).normDet) =
        (baseToLiveNormalProjection f x z).toLinearMap.normDet
  rw [LinearMap.normDet_comp_of_finrank_eq
    (baseToLiveNormalProjection f x z).toLinearMap
    (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).subtypeL.toLinearMap
    (finrank_submersionNormalSpace_eq_of_fderiv_range_eq f x z hrange)]
  have hsubtype :
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).subtypeL.toLinearMap.normDet = 1 := by
    exact (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).subtypeₗᵢ.normDet_eq_one
  rw [hsubtype, one_mul]

/-- Restrict the explicit frozen projector to the fixed normal space at the
selected base point.  Its codomain is the ambient Euclidean space, hence all
nearby operators live in one fixed normed operator space. -/
def frozenAmbientBaseNormalProjection
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x →L[ℝ] E :=
  (frozenResidualKernelProjector
    (fderiv ℝ (derivativeRangeResidual f x) z)).comp
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x).subtypeL

/-- Fixed-domain Gram determinant of the ambient frozen normal projection. -/
def frozenAmbientBaseNormalGramDet
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) : ℝ :=
  ((frozenAmbientBaseNormalProjection f x z).adjoint ∘L
    frozenAmbientBaseNormalProjection f x z).det

/-- Nonnegative volume factor of the frozen ambient projection.  Keeping this
as a square-root Gram field gives a continuous, fixed-domain representative
of the angular correction before it is identified with the live normal
projection on an owned cell. -/
def frozenAmbientBaseNormalGramFactor
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) : ℝ :=
  √(frozenAmbientBaseNormalGramDet f x z)

/-- Surjectivity of `B` makes the fixed-codomain Gram operator invertible.
This is derived from the exact adjoint-range identity, not inserted as a
conditioning assumption. -/
theorem isUnit_frozenResidualGram_of_submersion
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤) :
    IsUnit (frozenResidualGram B) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  have hsurj : Function.Surjective (frozenResidualGram B) := by
    apply LinearMap.range_eq_top.mp
    change (B.toLinearMap ∘ₗ LinearMap.adjoint B.toLinearMap).range = ⊤
    rw [LinearMap.range_self_comp_adjoint, hsubmersion]
  exact ⟨(LinearMap.injective_iff_surjective.mpr hsurj), hsurj⟩

/-- At a submersion, the residual Gram followed by its explicit inverse is
the identity. -/
theorem frozenResidualGram_mul_inverse_eq_id_of_submersion
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤) :
    frozenResidualGram B ∘L Ring.inverse (frozenResidualGram B) = ContinuousLinearMap.id ℝ G := by
  change frozenResidualGram B * Ring.inverse (frozenResidualGram B) = 1
  exact Ring.mul_inverse_cancel _ (isUnit_frozenResidualGram_of_submersion B hsubmersion)

/-- The inverse followed by the residual Gram is likewise the identity. -/
theorem inverse_mul_frozenResidualGram_eq_id_of_submersion
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤) :
    Ring.inverse (frozenResidualGram B) ∘L frozenResidualGram B = ContinuousLinearMap.id ℝ G := by
  change Ring.inverse (frozenResidualGram B) * frozenResidualGram B = 1
  exact Ring.inverse_mul_cancel _ (isUnit_frozenResidualGram_of_submersion B hsubmersion)

/-- The fixed-residual Gram field varies continuously under the actual `C¹`
hypothesis.  It has a fixed endomorphism codomain, so this is ordinary
operator continuity rather than continuity of a selected frame. -/
theorem continuous_frozenResidualGram
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    Continuous (fun z => frozenResidualGram
      (fderiv ℝ (derivativeRangeResidual f x) z)) := by
  let residual := derivativeRangeResidual f x
  have hderiv : Continuous (fderiv ℝ residual) :=
    (contDiff_derivativeRangeResidual f hf x).continuous_fderiv (by norm_num)
  have hadjoint : Continuous (fun z => (fderiv ℝ residual z).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hderiv
  have houter : Continuous (fun z =>
      (ContinuousLinearMap.compL ℝ (fderiv ℝ f x).toLinearMap.range E
        (fderiv ℝ f x).toLinearMap.range) (fderiv ℝ residual z)) :=
    (ContinuousLinearMap.compL ℝ (fderiv ℝ f x).toLinearMap.range E
      (fderiv ℝ f x).toLinearMap.range).continuous.comp hderiv
  simpa [frozenResidualGram] using houter.clm_apply hadjoint

/-- The explicit Gram inverse is continuous at the selected residual
submersion.  This is the non-frame local normal-rotation control atom. -/
theorem continuousAt_inverse_frozenResidualGram_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ContinuousAt (fun z => Ring.inverse (frozenResidualGram
      (fderiv ℝ (derivativeRangeResidual f x) z))) x := by
  have hinv : ContinuousAt (Ring.inverse :
      ((fderiv ℝ f x).toLinearMap.range →L[ℝ] (fderiv ℝ f x).toLinearMap.range) →
        ((fderiv ℝ f x).toLinearMap.range →L[ℝ] (fderiv ℝ f x).toLinearMap.range))
      (frozenResidualGram (fderiv ℝ (derivativeRangeResidual f x) x)) :=
    NormedRing.inverse_continuousAt
      (isUnit_frozenResidualGram_of_submersion
        (fderiv ℝ (derivativeRangeResidual f x) x)
        (derivativeRangeResidual_submersion f hf x)).unit
  have hgram : ContinuousAt (fun z => frozenResidualGram
      (fderiv ℝ (derivativeRangeResidual f x) z)) x :=
    (continuous_frozenResidualGram f hf x).continuousAt
  change ContinuousAt (Ring.inverse ∘ fun z => frozenResidualGram
    (fderiv ℝ (derivativeRangeResidual f x) z)) x
  exact hinv.comp_of_eq hgram rfl

/-- The complete explicit projector field is continuous at the selected cell
centre.  The proof is a composition of derivative, adjoint, fixed-Gram
inverse, and operator-composition continuity; in particular it does not
appeal to continuity of any Borel normal frame. -/
theorem continuousAt_frozenResidualKernelProjector_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ContinuousAt (fun z => frozenResidualKernelProjector
      (fderiv ℝ (derivativeRangeResidual f x) z)) x := by
  let residual := derivativeRangeResidual f x
  have hderiv : ContinuousAt (fderiv ℝ residual) x :=
    ((contDiff_derivativeRangeResidual f hf x).continuous_fderiv (by norm_num)).continuousAt
  have hadjoint : ContinuousAt (fun z => (fderiv ℝ residual z).adjoint) x :=
    ContinuousLinearMap.adjoint.continuousAt.comp hderiv
  have hinverse : ContinuousAt (fun z => Ring.inverse
      (frozenResidualGram (fderiv ℝ residual z))) x :=
    continuousAt_inverse_frozenResidualGram_at_base f hf x
  have hleft_outer : ContinuousAt (fun z =>
      (ContinuousLinearMap.compL ℝ (fderiv ℝ f x).toLinearMap.range
        (fderiv ℝ f x).toLinearMap.range E) (fderiv ℝ residual z).adjoint) x :=
    (ContinuousLinearMap.compL ℝ (fderiv ℝ f x).toLinearMap.range
      (fderiv ℝ f x).toLinearMap.range E).continuous.continuousAt.comp hadjoint
  have hleft : ContinuousAt (fun z => (fderiv ℝ residual z).adjoint ∘L
      Ring.inverse (frozenResidualGram (fderiv ℝ residual z))) x :=
    hleft_outer.clm_apply hinverse
  have hfull_outer : ContinuousAt (fun z =>
      (ContinuousLinearMap.compL ℝ E (fderiv ℝ f x).toLinearMap.range E)
        ((fderiv ℝ residual z).adjoint ∘L
          Ring.inverse (frozenResidualGram (fderiv ℝ residual z)))) x :=
    (ContinuousLinearMap.compL ℝ E (fderiv ℝ f x).toLinearMap.range E).continuous.continuousAt.comp hleft
  change ContinuousAt (fun z => (fderiv ℝ residual z).adjoint ∘L
    Ring.inverse (frozenResidualGram (fderiv ℝ residual z)) ∘L
      fderiv ℝ residual z) x
  exact hfull_outer.clm_apply hderiv

/-- Quantitative local form of the projector continuity: any prescribed
operator-norm error is reached on a genuine positive ambient ball.  A finite
head can later take the minimum of these derived radii; no radius is stored
as a geometry-field input. -/
theorem exists_pos_radius_frozenResidualKernelProjector_sub_norm_lt
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      ‖frozenResidualKernelProjector
          (fderiv ℝ (derivativeRangeResidual f x) z) -
        frozenResidualKernelProjector
          (fderiv ℝ (derivativeRangeResidual f x) x)‖ < delta := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
    (continuousAt_frozenResidualKernelProjector_at_base f hf x) delta hdelta
  refine ⟨r, hr, ?_⟩
  intro z hz
  simpa [dist_eq_norm] using hball hz

/-- A finite head of selected cells has one positive projector-modulus radius.
The radius is the actual finite infimum of the per-centre radii derived above,
so no uniform reach, frame, or conditioning parameter is added to NSR-S. -/
theorem exists_common_pos_radius_frozenResidualKernelProjector_sub_norm_lt
    {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (centres : ι → E)
    (head : Finset ι) (hhead : head.Nonempty) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ∈ head, ∀ z ∈ Metric.ball (centres i) r,
      ‖frozenResidualKernelProjector
          (fderiv ℝ (derivativeRangeResidual f (centres i)) z) -
        frozenResidualKernelProjector
          (fderiv ℝ (derivativeRangeResidual f (centres i)) (centres i))‖ < delta := by
  choose radius hradius hbound using fun i =>
    exists_pos_radius_frozenResidualKernelProjector_sub_norm_lt
      f hf (centres i) delta hdelta
  let r : ℝ := head.inf' hhead radius
  refine ⟨r, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff _).mpr fun i _hi => hradius i
  · intro i hi z hz
    have hle : r ≤ radius i := by
      exact Finset.inf'_le _ hi
    have hz' : z ∈ Metric.ball (centres i) (radius i) := by
      exact Metric.mem_ball.mpr (lt_of_lt_of_le hz hle)
    exact hbound i z hz'

/-- The explicit Gram formula is exactly the orthogonal projection onto the
canonical normal space of a surjective residual derivative.  This is the
finite-dimensional proof of the familiar pseudoinverse identity, obtained
here from `B B†` being a genuine unit. -/
theorem frozenResidualKernelProjector_eq_normal_starProjection_of_submersion
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤) :
    frozenResidualKernelProjector B =
      (B.toLinearMap.ker)ᗮ.starProjection := by
  apply ContinuousLinearMap.ext
  intro v
  let w : E := frozenResidualKernelProjector B v
  have hw : w ∈ (B.toLinearMap.ker)ᗮ := by
    rw [B.toLinearMap.orthogonal_ker]
    refine ⟨Ring.inverse (frozenResidualGram B) (B v), ?_⟩
    rfl
  have hzero : B (v - w) = 0 := by
    rw [map_sub]
    dsimp [w, frozenResidualKernelProjector]
    change B v - (frozenResidualGram B)
      (Ring.inverse (frozenResidualGram B) (B v)) = 0
    have hidentity := frozenResidualGram_mul_inverse_eq_id_of_submersion B hsubmersion
    rw [← ContinuousLinearMap.comp_apply, hidentity]
    simp
  have hkernel : v - w ∈ B.toLinearMap.ker := by
    simpa [LinearMap.mem_ker] using hzero
  have horthogonal : v - w ∈ ((B.toLinearMap.ker)ᗮ)ᗮ := by
    simpa using hkernel
  change w = (B.toLinearMap.ker)ᗮ.starProjection v
  symm
  exact Submodule.eq_starProjection_of_mem_orthogonal hw horthogonal

/-- A residual right inverse becomes a normal right inverse after the
explicit Gram projector.  This is the algebraic C7 step: no moving frame or
pseudoinverse axiom is used, and the normal component is computed by the
project's already-verified `B† (B B†)⁻¹ B` formula. -/
theorem frozenResidualKernelProjector_comp_rightInverse_eq_canonical
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) :
    (frozenResidualKernelProjector B).comp L =
      B.adjoint.comp (Ring.inverse (frozenResidualGram B)) := by
  apply ContinuousLinearMap.ext
  intro g
  have hg : B (L g) = g := by
    have happly := congrArg (fun T : G →L[ℝ] G => T g) hright
    simpa [ContinuousLinearMap.comp_apply] using happly
  simp only [frozenResidualKernelProjector, ContinuousLinearMap.comp_apply]
  rw [hg]

/-- The Gram-projected right inverse is still a right inverse of a
submersive residual derivative.  Combined with the preceding theorem this
is the exact projection statement needed in C7 before comparing its volume
to the live normal Gram. -/
theorem comp_frozenResidualKernelProjector_comp_rightInverse_eq_id_of_submersion
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) :
    B.comp ((frozenResidualKernelProjector B).comp L) =
      ContinuousLinearMap.id ℝ G := by
  rw [frozenResidualKernelProjector_comp_rightInverse_eq_canonical B L hright]
  rw [← ContinuousLinearMap.comp_assoc]
  exact frozenResidualGram_mul_inverse_eq_id_of_submersion B hsubmersion

/-- The tangent remainder of a residual right inverse is killed by the
residual derivative after subtracting its Gram-projected normal component.
This is the exact kernel-valued defect from which the C3 product shear is
constructed. -/
theorem comp_rightInverse_sub_projectedRightInverse_eq_zero
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) :
    B.comp (L - (frozenResidualKernelProjector B).comp L) = 0 := by
  apply ContinuousLinearMap.ext
  intro g
  have hL := congrArg (fun T : G →L[ℝ] G => T g) hright
  have hP := congrArg (fun T : G →L[ℝ] G => T g)
    (comp_frozenResidualKernelProjector_comp_rightInverse_eq_id_of_submersion
      B L hsubmersion hright)
  have hEq : B (L g) = B ((frozenResidualKernelProjector B) (L g)) := by
    exact hL.trans hP.symm
  simpa [ContinuousLinearMap.comp_apply] using sub_eq_zero.mpr hEq

/-- The precise tangent-valued remainder of a residual right inverse after
its Gram-projected normal component is removed. -/
noncomputable def rightInverseTangentRemainder
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) :
    G →L[ℝ] B.toLinearMap.ker :=
  ContinuousLinearMap.codRestrict (L - (frozenResidualKernelProjector B).comp L)
    B.toLinearMap.ker (fun g => by
      rw [LinearMap.mem_ker]
      have hzero := congrArg (fun T : G →L[ℝ] G => T g)
        (comp_rightInverse_sub_projectedRightInverse_eq_zero B L hsubmersion hright)
      simpa [ContinuousLinearMap.comp_apply] using hzero)

/-- The subtype-valued remainder has exactly the expected ambient action. -/
theorem rightInverseTangentRemainder_apply_coe
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) (g : G) :
    ((rightInverseTangentRemainder B L hsubmersion hright g : B.toLinearMap.ker) : E) =
      L g - (frozenResidualKernelProjector B) (L g) := by
  rfl

/-- The Gram-projected right inverse, with its codomain restricted to the
canonical normal space.  Its membership proof comes from the proved
orthogonal-projection identity, so the construction does not select a frame
or a complement by choice. -/
noncomputable def frozenResidualNormalRightInverse
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤) :
    G →L[ℝ] VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalSpace B :=
  ContinuousLinearMap.codRestrict ((frozenResidualKernelProjector B).comp L)
    (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalSpace B) (fun g => by
      rw [frozenResidualKernelProjector_eq_normal_starProjection_of_submersion B hsubmersion]
      exact Submodule.starProjection_apply_mem _ _)

/-- Transport the tangent-valued right-inverse remainder back to any chosen
tangent-coordinate equivalence.  In C3 this equivalence is the actual
derivative of the fixed inverse slice. -/
noncomputable def rightInverseShearParameter
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    G →L[ℝ] K :=
  tangentEquiv.symm.toContinuousLinearMap.comp
    (rightInverseTangentRemainder B L hsubmersion hright)

/-- The unprojected right inverse equals its canonical normal inverse plus
the tangent block generated by the typed shear parameter.  This is the exact
off-diagonal identity needed before applying the unit-shear determinant
lemma. -/
theorem rightInverse_eq_normalInverse_add_tangentShear
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) (g : G) :
    L g = (frozenResidualNormalRightInverse B L hsubmersion g : E) +
      (tangentEquiv (rightInverseShearParameter B L hsubmersion hright tangentEquiv g) : E) := by
  have htan : tangentEquiv
      (rightInverseShearParameter B L hsubmersion hright tangentEquiv g) =
        rightInverseTangentRemainder B L hsubmersion hright g := by
    change tangentEquiv (tangentEquiv.symm
      (rightInverseTangentRemainder B L hsubmersion hright g)) = _
    exact tangentEquiv.apply_symm_apply _
  change L g = (frozenResidualKernelProjector B) (L g) +
    (tangentEquiv (rightInverseShearParameter B L hsubmersion hright tangentEquiv g) : E)
  rw [htan]
  change L g = (frozenResidualKernelProjector B) (L g) +
    (L g - (frozenResidualKernelProjector B) (L g))
  abel

/-- The normal-valued Gram right inverse is a genuine inverse on the residual
side.  This packages C7 in the canonical normal subtype, ready for a volume
calculation. -/
theorem canonicalNormalRestriction_comp_frozenResidualNormalRightInverse_eq_id
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) :
    (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction B).comp
      (frozenResidualNormalRightInverse B L hsubmersion) =
        ContinuousLinearMap.id ℝ G := by
  apply ContinuousLinearMap.ext
  intro g
  change B ((frozenResidualKernelProjector B) (L g)) = g
  have happly := congrArg (fun T : G →L[ℝ] G => T g)
    (comp_frozenResidualKernelProjector_comp_rightInverse_eq_id_of_submersion
      B L hsubmersion hright)
  simpa [ContinuousLinearMap.comp_apply] using happly

/-- The projected Gram right inverse is not merely some normal-valued right
inverse: it is exactly the inverse of the derivative restricted to the
canonical normal space.  This identifies the C7 construction with the
intrinsic normal inverse used by the fixed-slice geometry. -/
theorem frozenResidualNormalRightInverse_eq_canonicalNormalRestrictionEquiv_symm
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) :
    (frozenResidualNormalRightInverse B L hsubmersion).toLinearMap =
      (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestrictionEquiv
        B hsubmersion).symm.toLinearMap := by
  apply LinearMap.ext
  intro g
  apply VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction_injective B
  have hleft := congrArg (fun T : G →L[ℝ] G => T g)
    (canonicalNormalRestriction_comp_frozenResidualNormalRightInverse_eq_id
      B L hsubmersion hright)
  have hright_apply :
      VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction B
        ((VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestrictionEquiv
          B hsubmersion).symm g) = g := by
    change (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestrictionEquiv
      B hsubmersion)
        ((VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestrictionEquiv
          B hsubmersion).symm g) = g
    exact (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestrictionEquiv
      B hsubmersion).apply_symm_apply g
  simpa [ContinuousLinearMap.comp_apply] using hleft.trans hright_apply.symm

/-- Exact normal-volume reciprocal identity for the canonical normal-valued
right inverse.  This is a finite-dimensional determinant theorem, not yet a
nonlinear fixed-slice or coarea statement. -/
theorem normalGramFactor_mul_normalGramFactor_frozenResidualNormalRightInverse_eq_one
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) :
    VPSP.P1RectangularNormalGram.normalGramFactor
      (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction B) *
      VPSP.P1RectangularNormalGram.normalGramFactor
        (frozenResidualNormalRightInverse B L hsubmersion) = 1 := by
  let A := VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction B
  let N := frozenResidualNormalRightInverse B L hsubmersion
  have hcomp : A.toLinearMap.comp N.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro g
    have happly := congrArg (fun T : G →L[ℝ] G => T g)
      (canonicalNormalRestriction_comp_frozenResidualNormalRightInverse_eq_id
        B L hsubmersion hright)
    simpa [A, N, ContinuousLinearMap.comp_apply] using happly
  have hdim : Module.finrank ℝ G = Module.finrank ℝ
      (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalSpace B) := by
    exact (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestrictionEquiv
      B hsubmersion).symm.finrank_eq
  have hdet := LinearMap.normDet_comp_of_finrank_eq N.toLinearMap A.toLinearMap hdim
  rw [hcomp, LinearMap.normDet_id] at hdet
  simpa [VPSP.P1RectangularNormalGram.normalGramFactor, A, N] using hdet.symm

/-- Reciprocal form of the preceding normal-volume identity.  Positivity of
the canonical normal restriction is derived from geometry, so division here
does not hide a nondegeneracy assumption. -/
theorem normalGramFactor_frozenResidualNormalRightInverse_eq_inv
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) :
    VPSP.P1RectangularNormalGram.normalGramFactor
        (frozenResidualNormalRightInverse B L hsubmersion) =
      (VPSP.P1RectangularNormalGram.normalGramFactor
        (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction B))⁻¹ := by
  let J := VPSP.P1RectangularNormalGram.normalGramFactor
    (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction B)
  let I := VPSP.P1RectangularNormalGram.normalGramFactor
    (frozenResidualNormalRightInverse B L hsubmersion)
  have hJ : J ≠ 0 := by
    exact ne_of_gt
      (VPSP.P1FiniteDimensionalSubmersionNormal.normalGramFactor_canonicalNormalRestriction_pos B)
  apply mul_left_cancel₀ hJ
  calc
    J * I = 1 := by
      exact normalGramFactor_mul_normalGramFactor_frozenResidualNormalRightInverse_eq_one
        B L hsubmersion hright
    _ = J * J⁻¹ := (mul_inv_cancel₀ hJ).symm

/-- At the selected point, the explicit frozen-residual projector is the
orthogonal projector onto the original map's intrinsic normal space.  The
identification uses the proved kernel equality of the rank-selected residual
and the original derivative. -/
theorem frozenResidualKernelProjector_at_base_eq_original_normalProjection
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    frozenResidualKernelProjector
      (fderiv ℝ (derivativeRangeResidual f x) x) =
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x).starProjection := by
  calc
    frozenResidualKernelProjector
        (fderiv ℝ (derivativeRangeResidual f x) x) =
        ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)ᗮ.starProjection :=
      frozenResidualKernelProjector_eq_normal_starProjection_of_submersion _
        (derivativeRangeResidual_submersion f hf x)
    _ = (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace
        (derivativeRangeResidual f x) x).starProjection := rfl
    _ = (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x).starProjection := by
      rw [submersionNormalSpace_derivativeRangeResidual_eq f hf x]

/-- At the selected base, the frozen ambient representative is simply the
subtype inclusion of the base normal space. -/
theorem frozenAmbientBaseNormalProjection_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    frozenAmbientBaseNormalProjection f x x =
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x).subtypeL := by
  rw [frozenAmbientBaseNormalProjection,
    frozenResidualKernelProjector_at_base_eq_original_normalProjection f hf x]
  apply ContinuousLinearMap.ext
  intro n
  change ((VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x).orthogonalProjectionOnto
      (n : E) : E) = n
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self n)

/-- The frozen ambient normal projection has the unit volume factor at the
selected base.  This is the normalization point for the local angular error. -/
theorem normalGramFactor_frozenAmbientBaseNormalProjection_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    VPSP.P1RectangularNormalGram.normalGramFactor
      (frozenAmbientBaseNormalProjection f x x) = 1 := by
  rw [frozenAmbientBaseNormalProjection_at_base f hf x]
  exact (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x).subtypeₗᵢ.normDet_eq_one

/-- The square-root frozen Gram factor agrees exactly with the rectangular
normal volume of its ambient representative. -/
theorem frozenAmbientBaseNormalGramFactor_eq_normalGramFactor
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    frozenAmbientBaseNormalGramFactor f x z =
      VPSP.P1RectangularNormalGram.normalGramFactor
        (frozenAmbientBaseNormalProjection f x z) := by
  rw [frozenAmbientBaseNormalGramFactor, frozenAmbientBaseNormalGramDet,
    ← VPSP.P1RectangularNormalGram.normalGramFactor_sq_eq_det_adjoint_comp]
  simpa [abs_of_nonneg (VPSP.P1RectangularNormalGram.normalGramFactor_nonneg _)] using
    (Real.sqrt_sq_eq_abs (VPSP.P1RectangularNormalGram.normalGramFactor
      (frozenAmbientBaseNormalProjection f x z)))

/-- The frozen ambient projection is continuous at the selected base inside a
single fixed operator space. -/
theorem continuousAt_frozenAmbientBaseNormalProjection_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ContinuousAt (fun z => frozenAmbientBaseNormalProjection f x z) x := by
  have hprojection : ContinuousAt (fun z => frozenResidualKernelProjector
      (fderiv ℝ (derivativeRangeResidual f x) z)) x :=
    continuousAt_frozenResidualKernelProjector_at_base f hf x
  have houter : ContinuousAt (fun z =>
      (ContinuousLinearMap.compL ℝ
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x) E E)
        (frozenResidualKernelProjector
          (fderiv ℝ (derivativeRangeResidual f x) z))) x :=
    (ContinuousLinearMap.compL ℝ
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x) E E).continuous.continuousAt.comp
        hprojection
  change ContinuousAt (fun z =>
    (frozenResidualKernelProjector
      (fderiv ℝ (derivativeRangeResidual f x) z)).comp
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x).subtypeL) x
  exact houter.clm_apply continuousAt_const

/-- The fixed-domain frozen Gram determinant is continuous at the selected
base.  This is the determinant perturbation step, expressed without choosing
coordinates or a moving normal frame. -/
theorem continuousAt_frozenAmbientBaseNormalGramDet_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ContinuousAt (fun z => frozenAmbientBaseNormalGramDet f x z) x := by
  have hprojection : ContinuousAt (fun z => frozenAmbientBaseNormalProjection f x z) x :=
    continuousAt_frozenAmbientBaseNormalProjection_at_base f hf x
  have hadjoint : ContinuousAt (fun z =>
      (frozenAmbientBaseNormalProjection f x z).adjoint) x :=
    ContinuousLinearMap.adjoint.continuousAt.comp hprojection
  have houter : ContinuousAt (fun z =>
      (ContinuousLinearMap.compL ℝ
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x) E
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x))
        (frozenAmbientBaseNormalProjection f x z).adjoint) x :=
    (ContinuousLinearMap.compL ℝ
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x) E
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x)).continuous.continuousAt.comp
        hadjoint
  have hgram : ContinuousAt (fun z =>
      (frozenAmbientBaseNormalProjection f x z).adjoint ∘L
        frozenAmbientBaseNormalProjection f x z) x :=
    houter.clm_apply hprojection
  change ContinuousAt (fun z =>
    ((frozenAmbientBaseNormalProjection f x z).adjoint ∘L
      frozenAmbientBaseNormalProjection f x z).det) x
  exact ContinuousLinearMap.continuous_det.continuousAt.comp hgram

/-- The frozen angular volume factor is continuous at the selected base. -/
theorem continuousAt_frozenAmbientBaseNormalGramFactor_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ContinuousAt (fun z => frozenAmbientBaseNormalGramFactor f x z) x := by
  exact Real.continuous_sqrt.continuousAt.comp
    (continuousAt_frozenAmbientBaseNormalGramDet_at_base f hf x)

/-- Quantitative determinant perturbation: on a genuine ambient ball the
frozen angular volume lies within any prescribed error of one. -/
theorem exists_pos_radius_frozenAmbientBaseNormalGramFactor_sub_one_lt
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      |frozenAmbientBaseNormalGramFactor f x z - 1| < delta := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
    (continuousAt_frozenAmbientBaseNormalGramFactor_at_base f hf x) delta hdelta
  refine ⟨r, hr, ?_⟩
  intro z hz
  have hbase := normalGramFactor_frozenAmbientBaseNormalProjection_at_base f hf x
  rw [← frozenAmbientBaseNormalGramFactor_eq_normalGramFactor] at hbase
  simpa [dist_eq_norm, Real.norm_eq_abs, hbase] using hball hz

/-- A same-point live-projector identification transports the frozen ambient
operator to the ambient representative of the actual base-to-live normal
projection.  This is an equality of maps with a common domain and codomain;
it does not identify normal subspaces at different points. -/
theorem frozenAmbientBaseNormalProjection_eq_ambientBaseToLiveNormalProjection_of_liveProjector
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hprojection : frozenResidualKernelProjector
      (fderiv ℝ (derivativeRangeResidual f x) z) =
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).starProjection) :
    frozenAmbientBaseNormalProjection f x z = ambientBaseToLiveNormalProjection f x z := by
  calc
    frozenAmbientBaseNormalProjection f x z =
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).starProjection.comp
          (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x).subtypeL := by
      simpa [frozenAmbientBaseNormalProjection] using
        congrArg (fun A : E →L[ℝ] E => A.comp
          (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f x).subtypeL) hprojection
    _ = ambientBaseToLiveNormalProjection f x z :=
      (ambientBaseToLiveNormalProjection_eq_live_starProjection_comp f x z).symm

/-- On a rank-stable point where the derived frozen projector is the true live
normal projector, the continuous frozen Gram factor is exactly the intrinsic
angular volume correction. -/
theorem frozenAmbientBaseNormalGramFactor_eq_baseToLiveNormalGramFactor_of_liveProjector
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hprojection : frozenResidualKernelProjector
      (fderiv ℝ (derivativeRangeResidual f x) z) =
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).starProjection)
    (hrange : Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range =
      Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range) :
    frozenAmbientBaseNormalGramFactor f x z =
      VPSP.P1RectangularNormalGram.normalGramFactor
        (baseToLiveNormalProjection f x z) := by
  rw [frozenAmbientBaseNormalGramFactor_eq_normalGramFactor,
    frozenAmbientBaseNormalProjection_eq_ambientBaseToLiveNormalProjection_of_liveProjector
      f x z hprojection,
    normalGramFactor_ambientBaseToLiveNormalProjection_eq f x z hrange]

/-- Quantitative live angular control.  The radius is derived from the
explicit fixed-Gram projector field; on any rank-stable same-point-owned
location it supplies the desired volume bound for `P_{N_z}|_{N_x}`. -/
theorem exists_pos_radius_baseToLiveNormalGramFactor_sub_one_lt_of_liveProjector
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      frozenResidualKernelProjector
          (fderiv ℝ (derivativeRangeResidual f x) z) =
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).starProjection →
      Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range =
        Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range →
      |VPSP.P1RectangularNormalGram.normalGramFactor
        (baseToLiveNormalProjection f x z) - 1| < delta := by
  obtain ⟨r, hr, hfactor⟩ :=
    exists_pos_radius_frozenAmbientBaseNormalGramFactor_sub_one_lt f hf x delta hdelta
  refine ⟨r, hr, ?_⟩
  intro z hz hprojection hrange
  rw [← frozenAmbientBaseNormalGramFactor_eq_baseToLiveNormalGramFactor_of_liveProjector
    f x z hprojection hrange]
  exact hfactor z hz

/-- Two-sided form of the local angular estimate.  For any tolerance below
one it is a positive multiplicative window around the exact base value one. -/
theorem exists_pos_radius_baseToLiveNormalGramFactor_two_sided_of_liveProjector
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (delta : ℝ)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      frozenResidualKernelProjector
          (fderiv ℝ (derivativeRangeResidual f x) z) =
        (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).starProjection →
      Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range =
        Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range →
      0 < 1 - delta ∧
      1 - delta < VPSP.P1RectangularNormalGram.normalGramFactor
        (baseToLiveNormalProjection f x z) ∧
      VPSP.P1RectangularNormalGram.normalGramFactor
        (baseToLiveNormalProjection f x z) < 1 + delta := by
  obtain ⟨r, hr, hbound⟩ :=
    exists_pos_radius_baseToLiveNormalGramFactor_sub_one_lt_of_liveProjector f hf x delta hdelta
  refine ⟨r, hr, ?_⟩
  intro z hz hprojection hrange
  have h := abs_lt.mp (hbound z hz hprojection hrange)
  refine ⟨sub_pos.mpr hdelta_lt_one, ?_, ?_⟩ <;> linarith

/-- Algebraic conversion from the angular window to the intrinsic/fixed Gram
window.  This is deliberately separate from its geometric instantiation: the
only inputs are the previously proved exact factorization, positivity of the
fixed reference factor, and the two-sided normal-projection volume bound. -/
theorem liveNormalGramFactor_between_fixedNormalGramFactor_of_projection_window
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) (delta : ℝ)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1)
    (hrange : Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range =
      Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range)
    (hfixed_pos : 0 < fixedNormalGramFactor f x z)
    (hwindow : 1 - delta < VPSP.P1RectangularNormalGram.normalGramFactor
        (baseToLiveNormalProjection f x z) ∧
      VPSP.P1RectangularNormalGram.normalGramFactor
        (baseToLiveNormalProjection f x z) < 1 + delta) :
    fixedNormalGramFactor f x z / (1 + delta) <
        VPSP.P1RectangularNormalGram.normalGramFactor
          (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalRestriction f z) ∧
      VPSP.P1RectangularNormalGram.normalGramFactor
          (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalRestriction f z) <
        fixedNormalGramFactor f x z / (1 - delta) := by
  let Jfixed := fixedNormalGramFactor f x z
  let Jlive := VPSP.P1RectangularNormalGram.normalGramFactor
    (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalRestriction f z)
  let Jangle := VPSP.P1RectangularNormalGram.normalGramFactor
    (baseToLiveNormalProjection f x z)
  have hfactor : Jfixed = Jlive * Jangle := by
    simpa [Jfixed, Jlive, Jangle] using
      fixedNormalGramFactor_eq_liveNormalGram_mul_baseToLiveNormalProjection f x z hrange
  have hangle_pos : 0 < Jangle := by
    dsimp [Jangle]
    exact lt_trans (sub_pos.mpr hdelta_lt_one) hwindow.1
  have hlive_pos : 0 < Jlive := by
    by_contra hnot
    have hnonpos : Jlive ≤ 0 := le_of_not_gt hnot
    have hproduct : Jlive * Jangle ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnonpos hangle_pos.le
    rw [← hfactor] at hproduct
    exact (not_le_of_gt hfixed_pos) hproduct
  constructor
  · apply (div_lt_iff₀ (by linarith : 0 < 1 + delta)).mpr
    change Jfixed < Jlive * (1 + delta)
    rw [hfactor]
    exact mul_lt_mul_of_pos_left hwindow.2 hlive_pos
  · apply (lt_div_iff₀ (sub_pos.mpr hdelta_lt_one)).mpr
    change Jlive * (1 - delta) < Jfixed
    rw [hfactor]
    exact mul_lt_mul_of_pos_left hwindow.1 hlive_pos

/-- The inverse rank-selected chart transports every derived ambient control
ball back to a genuine target-coordinate ball.  This is the metric bridge
needed to apply the frozen-projector estimate on an owned fixed slice. -/
theorem exists_pos_radius_rankSelectedChart_symm_mapsTo_ambient_ball
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (r : ℝ) (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∀ q ∈ Metric.ball
        (rankSelectedOrthogonalProductChart f hf x x) s,
      (rankSelectedOrthogonalProductChart f hf x).symm q ∈ Metric.ball x r := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  have hx_source : x ∈ chart.source :=
    mem_rankSelectedOrthogonalProductChart_source f hf x
  have hx_target : chart x ∈ chart.target := chart.map_source hx_source
  have hcontinuous : ContinuousAt chart.symm (chart x) :=
    chart.continuousAt_symm hx_target
  have hbase : chart.symm (chart x) = x := chart.left_inv hx_source
  obtain ⟨s, hs, hball⟩ := Metric.continuousAt_iff.mp hcontinuous r hr
  refine ⟨s, hs, ?_⟩
  intro q hq
  change dist (chart.symm q) x < r
  calc
    dist (chart.symm q) x = dist (chart.symm q) (chart.symm (chart x)) :=
      (congrArg (fun v : E => dist (chart.symm q) v) hbase).symm
    _ < r := hball (by simpa [chart] using hq)

/-- Fixed-first-coordinate form of the inverse-chart metric transport.  This
is the exact normal/tangent slice used by the owned-cell kernel theorems; the
product's max metric is handled explicitly, rather than silently treated as
the Euclidean `WithLp 2` coordinate used later for integration. -/
theorem exists_pos_radius_rankSelectedChart_symm_fixedFirst_mapsTo_ambient_ball
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (r : ℝ) (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart f hf x x).2 s,
      (rankSelectedOrthogonalProductChart f hf x).symm
        ((rankSelectedOrthogonalProductChart f hf x x).1, u) ∈ Metric.ball x r := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  obtain ⟨s, hs, hchart⟩ :=
    exists_pos_radius_rankSelectedChart_symm_mapsTo_ambient_ball f hf x r hr
  refine ⟨s, hs, ?_⟩
  intro u hu
  apply hchart ((chart x).1, u)
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [chart] using hs, by simpa [chart] using hu⟩

/-- Whenever a frozen residual derivative is a submersion and its kernel has
been proved equal to the true derivative kernel at the *same* point, the
explicit fixed-Gram formula is the live intrinsic normal projection.  This
separates the valid same-point bridge from the false cross-point claim that
the kernels are constant on a curved stratum. -/
theorem frozenResidualKernelProjector_eq_live_normalProjection_of_samePoint_kernel
    {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (f : E → F) (z : E) (B : E →L[ℝ] G)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hker : B.toLinearMap.ker = (fderiv ℝ f z).toLinearMap.ker) :
    frozenResidualKernelProjector B =
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).starProjection := by
  apply ContinuousLinearMap.ext
  intro v
  let w : E := frozenResidualKernelProjector B v
  have hwB : w ∈ (B.toLinearMap.ker)ᗮ := by
    rw [B.toLinearMap.orthogonal_ker]
    refine ⟨Ring.inverse (frozenResidualGram B) (B v), ?_⟩
    rfl
  have hw : w ∈ VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z := by
    change w ∈ ((fderiv ℝ f z).toLinearMap.ker)ᗮ
    rwa [← hker]
  have hzero : B (v - w) = 0 := by
    rw [map_sub]
    dsimp [w, frozenResidualKernelProjector]
    change B v - (frozenResidualGram B)
      (Ring.inverse (frozenResidualGram B) (B v)) = 0
    have hidentity := frozenResidualGram_mul_inverse_eq_id_of_submersion B hsubmersion
    rw [← ContinuousLinearMap.comp_apply, hidentity]
    simp
  have hkernelB : v - w ∈ B.toLinearMap.ker := by
    simpa [LinearMap.mem_ker] using hzero
  have hkernel : v - w ∈ (fderiv ℝ f z).toLinearMap.ker := by
    rwa [hker] at hkernelB
  have horthogonal : v - w ∈
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z)ᗮ := by
    change v - w ∈ ((fderiv ℝ f z).toLinearMap.ker)ᗮᗮ
    simpa using hkernel
  change w = (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).starProjection v
  symm
  exact Submodule.eq_starProjection_of_mem_orthogonal hw horthogonal

/-- Pointwise zero-set equivalence upgrades to equality of derivative
kernels.  This tiny bridge is intentionally separate: owned-chart arguments
usually produce the implication pointwise in a vector, whereas normal-space
geometry consumes an equality of submodules. -/
theorem ker_eq_of_apply_eq_zero_iff
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] F) (B : E →L[ℝ] G)
    (hzero : ∀ w : E, A w = 0 ↔ B w = 0) :
    A.toLinearMap.ker = B.toLinearMap.ker := by
  ext w
  change A w = 0 ↔ B w = 0
  exact hzero w

/-- Application-facing form of the same-point bridge.  A literal owned cell
can feed its vectorwise frozen/true zero equivalence directly into the
projection theorem without any noncanonical frame conversion. -/
theorem frozenResidualKernelProjector_eq_live_normalProjection_of_apply_iff
    {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (f : E → F) (z : E) (B : E →L[ℝ] G)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hzero : ∀ w : E, B w = 0 ↔ fderiv ℝ f z w = 0) :
    frozenResidualKernelProjector B =
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace f z).starProjection :=
  frozenResidualKernelProjector_eq_live_normalProjection_of_samePoint_kernel f z B hsubmersion
    (ker_eq_of_apply_eq_zero_iff B (fderiv ℝ f z) hzero)

/-- The explicit Gram projector is a genuine live-normal projector on one
actual NSR-S owned slice ball.  All three inputs are derived on the *same*
shrunk ball: literal owned-cell kernel equivalence, rank-selected-chart
surjectivity of the frozen residual, and target/determinant regularity.  This
is the promised application of the non-frame formula to the project geometry.
-/
theorem exists_owned_frozenResidualKernelProjector_eq_liveNormalProjection_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        let chart := rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x
        let z := chart.symm ((chart x).1, u)
        frozenResidualKernelProjector
          (fderiv ℝ (derivativeRangeResidual data.forward x) z) =
            (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace
              data.forward z).starProjection := by
  rcases exists_owned_frozenResidualKernel_iff_forwardKernel_ball
    data hclean howner alpha hx target_to_ambient with ⟨r₁, hr₁, hkernel⟩
  rcases exists_owned_c1_inverseProductBall
    data hclean howner alpha hx target_to_ambient with ⟨r₂, hr₂, htarget, _howned, hregular⟩
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let a := (chart x).1
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro u hu
  have hu₁ : u ∈ Metric.ball (chart x).2 r₁ := by
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hu (min_le_left _ _))
  have hu₂ : u ∈ Metric.ball (chart x).2 r₂ := by
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hu (min_le_right _ _))
  have hq : (a, u) ∈ Metric.ball (chart x).1 r₂ ×ˢ Metric.ball (chart x).2 r₂ := by
    exact ⟨Metric.mem_ball.mpr (by simpa [a] using hr₂), hu₂⟩
  have hqtarget : (a, u) ∈ chart.target := htarget hq
  have hdet : (fderiv ℝ
      (ambientizedRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x target_to_ambient)
      (chart.symm (a, u))).det ≠ 0 :=
    (hregular (a, u) hq).1
  have hsubmersion :
      (fderiv ℝ (derivativeRangeResidual data.forward x)
        (chart.symm (a, u))).toLinearMap.range = ⊤ :=
    range_fderiv_frozenDerivativeRangeResidual_eq_top_of_rankSelectedChart
      data.forward (hclean.1.of_le (by norm_num)) x target_to_ambient a u hqtarget hdet
  exact frozenResidualKernelProjector_eq_live_normalProjection_of_apply_iff
    data.forward (chart.symm (a, u))
    (fderiv ℝ (derivativeRangeResidual data.forward x) (chart.symm (a, u)))
    hsubmersion (hkernel u (by simpa [chart] using hu₁))

/-- On one literal NSR-S owned fixed-slice cell, all three ingredients of the
angular comparison hold at once: the inverse-chart image stays in the
ambient Gram-control ball, the frozen projector is the same-point live
projector, and the true derivative rank is stable.  Consequently the live
base-to-normal volume has the explicit two-sided window around one. -/
theorem exists_owned_baseToLiveNormalGramFactor_two_sided_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        let chart := rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x
        let z := chart.symm ((chart x).1, u)
        0 < 1 - delta ∧
        1 - delta < VPSP.P1RectangularNormalGram.normalGramFactor
          (baseToLiveNormalProjection data.forward x z) ∧
        VPSP.P1RectangularNormalGram.normalGramFactor
          (baseToLiveNormalProjection data.forward x z) < 1 + delta := by
  have hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  obtain ⟨r₀, hr₀, hangular⟩ :=
    exists_pos_radius_baseToLiveNormalGramFactor_two_sided_of_liveProjector
      data.forward hf x delta hdelta hdelta_lt_one
  obtain ⟨s₀, hs₀, htransport⟩ :=
    exists_pos_radius_rankSelectedChart_symm_fixedFirst_mapsTo_ambient_ball
      data.forward hf x r₀ hr₀
  obtain ⟨r₁, hr₁, hprojector⟩ :=
    exists_owned_frozenResidualKernelProjector_eq_liveNormalProjection_ball
      data hclean howner alpha hx target_to_ambient
  obtain ⟨r₂, hr₂, hrank⟩ :=
    exists_owned_forward_finrank_range_eq_base_ball
      data hclean howner alpha hx target_to_ambient
  let chart := rankSelectedOrthogonalProductChart data.forward hf x
  let r : ℝ := min s₀ (min r₁ r₂)
  refine ⟨r, lt_min hs₀ (lt_min hr₁ hr₂), ?_⟩
  intro u hu
  have hu₀ : u ∈ Metric.ball (chart x).2 s₀ := by
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hu (min_le_left _ _))
  have hu₁ : u ∈ Metric.ball (chart x).2 r₁ := by
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hu₂ : u ∈ Metric.ball (chart x).2 r₂ := by
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hambient : chart.symm ((chart x).1, u) ∈ Metric.ball x r₀ :=
    htransport u (by simpa [chart] using hu₀)
  have hprojection : frozenResidualKernelProjector
      (fderiv ℝ (derivativeRangeResidual data.forward x)
        (chart.symm ((chart x).1, u))) =
      (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalSpace
        data.forward (chart.symm ((chart x).1, u))).starProjection :=
    hprojector u (by simpa [chart] using hu₁)
  have hrange : Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range =
      Module.finrank ℝ (fderiv ℝ data.forward
        (chart.symm ((chart x).1, u))).toLinearMap.range := by
    symm
    exact hrank u (by simpa [chart] using hu₂)
  exact hangular (chart.symm ((chart x).1, u)) hambient hprojection hrange

/-- The exact fixed/live Gram factorisation therefore gives a certified local
relative window for the *intrinsic* live normal volume itself.  This is the
N1 output used by the two-scale rescaling argument: it is derived on one
owned slice cell, and not inferred from constant rank or a moving frame. -/
theorem exists_owned_liveNormalGramFactor_between_fixedNormalGramFactor_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        let chart := rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x
        let z := chart.symm ((chart x).1, u)
        fixedNormalGramFactor data.forward x z / (1 + delta) <
          VPSP.P1RectangularNormalGram.normalGramFactor
            (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalRestriction data.forward z) ∧
        VPSP.P1RectangularNormalGram.normalGramFactor
            (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalRestriction data.forward z) <
          fixedNormalGramFactor data.forward x z / (1 - delta) := by
  have hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  obtain ⟨r₁, hr₁, hwindow⟩ :=
    exists_owned_baseToLiveNormalGramFactor_two_sided_ball
      data hclean howner alpha hx target_to_ambient delta hdelta hdelta_lt_one
  obtain ⟨s₂, hs₂, hfixed_pos⟩ :=
    exists_pos_radius_fixedNormalGramFactor_pos_on_ball data.forward hf x
  obtain ⟨r₂, hr₂, htransport⟩ :=
    exists_pos_radius_rankSelectedChart_symm_fixedFirst_mapsTo_ambient_ball
      data.forward hf x s₂ hs₂
  obtain ⟨r₃, hr₃, hrank⟩ :=
    exists_owned_forward_finrank_range_eq_base_ball
      data hclean howner alpha hx target_to_ambient
  let chart := rankSelectedOrthogonalProductChart data.forward hf x
  let r : ℝ := min r₁ (min r₂ r₃)
  refine ⟨r, lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro u hu
  have hu₁ : u ∈ Metric.ball (chart x).2 r₁ := by
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hu (min_le_left _ _))
  have hu₂ : u ∈ Metric.ball (chart x).2 r₂ := by
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hu₃ : u ∈ Metric.ball (chart x).2 r₃ := by
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hpos : 0 < fixedNormalGramFactor data.forward x (chart.symm ((chart x).1, u)) :=
    hfixed_pos _ (htransport u (by simpa [chart] using hu₂))
  have hrange : Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range =
      Module.finrank ℝ (fderiv ℝ data.forward
        (chart.symm ((chart x).1, u))).toLinearMap.range := by
    symm
    exact hrank u (by simpa [chart] using hu₃)
  have hlocal := hwindow u (by simpa [chart] using hu₁)
  exact liveNormalGramFactor_between_fixedNormalGramFactor_of_projection_window
    data.forward x (chart.symm ((chart x).1, u)) delta hdelta hdelta_lt_one hrange hpos
      ⟨hlocal.2.1, hlocal.2.2⟩

/-- A finite selected family of actual owned cells has one common reciprocal-
Gram radius.  The family carries its genuine stratum witnesses and inverse
coordinate equivalences pointwise; only the radius is assembled by a finite
infimum.  Thus this theorem is a finite-head refinement, not an added atlas
or a hidden global uniformity assumption. -/
theorem exists_common_pos_radius_owned_liveNormalGramFactor_between_fixedNormalGramFactor_ball
    {d m : ℕ} {ι κ : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (centres : κ → NSRSAmbient d) (labels : κ → ι)
    (hcentre : ∀ i, centres i ∈ data.stratum (labels i))
    (target_to_ambient : ∀ i,
      ((fderiv ℝ data.forward (centres i)).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward (centres i)) (centres i)).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (head : Finset κ) (hhead : head.Nonempty)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ∈ head, ∀ u ∈ Metric.ball
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (centres i) (centres i)).2 r,
      let chart := rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (centres i)
      let z := chart.symm ((chart (centres i)).1, u)
      fixedNormalGramFactor data.forward (centres i) z / (1 + delta) <
        VPSP.P1RectangularNormalGram.normalGramFactor
          (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalRestriction data.forward z) ∧
      VPSP.P1RectangularNormalGram.normalGramFactor
          (VPSP.P1FiniteDimensionalSubmersionNormal.submersionNormalRestriction data.forward z) <
        fixedNormalGramFactor data.forward (centres i) z / (1 - delta) := by
  choose radius hradius hbound using fun i =>
    exists_owned_liveNormalGramFactor_between_fixedNormalGramFactor_ball
      data hclean howner (labels i) (hcentre i) (target_to_ambient i)
        delta hdelta hdelta_lt_one
  let r : ℝ := head.inf' hhead radius
  refine ⟨r, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff _).mpr fun i _hi => hradius i
  · intro i hi u hu
    have hle : r ≤ radius i := Finset.inf'_le _ hi
    have hu' : u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (centres i) (centres i)).2 (radius i) :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hu hle)
    exact hbound i u hu'

end

end VPSP.P2NSRSFrozenGramProjection

#print axioms VPSP.P2NSRSFrozenGramProjection.isUnit_frozenResidualGram_of_submersion
#print axioms VPSP.P2NSRSFrozenGramProjection.continuous_frozenResidualGram
#print axioms VPSP.P2NSRSFrozenGramProjection.continuousAt_inverse_frozenResidualGram_at_base
#print axioms VPSP.P2NSRSFrozenGramProjection.continuousAt_frozenResidualKernelProjector_at_base
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_pos_radius_frozenResidualKernelProjector_sub_norm_lt
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_common_pos_radius_frozenResidualKernelProjector_sub_norm_lt
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenResidualNormalRightInverse_eq_canonicalNormalRestrictionEquiv_symm
#print axioms VPSP.P2NSRSFrozenGramProjection.comp_rightInverse_sub_projectedRightInverse_eq_zero
#print axioms VPSP.P2NSRSFrozenGramProjection.rightInverseTangentRemainder
#print axioms VPSP.P2NSRSFrozenGramProjection.rightInverseTangentRemainder_apply_coe
#print axioms VPSP.P2NSRSFrozenGramProjection.rightInverseShearParameter
#print axioms VPSP.P2NSRSFrozenGramProjection.rightInverse_eq_normalInverse_add_tangentShear
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenResidualKernelProjector_eq_normal_starProjection_of_submersion
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenResidualKernelProjector_at_base_eq_original_normalProjection
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenAmbientBaseNormalProjection_at_base
#print axioms VPSP.P2NSRSFrozenGramProjection.normalGramFactor_frozenAmbientBaseNormalProjection_at_base
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenAmbientBaseNormalGramFactor_eq_normalGramFactor
#print axioms VPSP.P2NSRSFrozenGramProjection.continuousAt_frozenAmbientBaseNormalProjection_at_base
#print axioms VPSP.P2NSRSFrozenGramProjection.continuousAt_frozenAmbientBaseNormalGramDet_at_base
#print axioms VPSP.P2NSRSFrozenGramProjection.continuousAt_frozenAmbientBaseNormalGramFactor_at_base
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_pos_radius_frozenAmbientBaseNormalGramFactor_sub_one_lt
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenAmbientBaseNormalProjection_eq_ambientBaseToLiveNormalProjection_of_liveProjector
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenAmbientBaseNormalGramFactor_eq_baseToLiveNormalGramFactor_of_liveProjector
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_pos_radius_baseToLiveNormalGramFactor_sub_one_lt_of_liveProjector
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_pos_radius_baseToLiveNormalGramFactor_two_sided_of_liveProjector
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_pos_radius_rankSelectedChart_symm_mapsTo_ambient_ball
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_pos_radius_rankSelectedChart_symm_fixedFirst_mapsTo_ambient_ball
#print axioms VPSP.P2NSRSFrozenGramProjection.liveNormalGramFactor_between_fixedNormalGramFactor_of_projection_window
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenResidualKernelProjector_eq_live_normalProjection_of_samePoint_kernel
#print axioms VPSP.P2NSRSFrozenGramProjection.ker_eq_of_apply_eq_zero_iff
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenResidualKernelProjector_eq_live_normalProjection_of_apply_iff
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_owned_frozenResidualKernelProjector_eq_liveNormalProjection_ball
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_owned_baseToLiveNormalGramFactor_two_sided_ball
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_owned_liveNormalGramFactor_between_fixedNormalGramFactor_ball
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_common_pos_radius_owned_liveNormalGramFactor_between_fixedNormalGramFactor_ball
