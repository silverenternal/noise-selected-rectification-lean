import Research.NoiseSelectedRectification.P2NSRSFrozenAdjointGram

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

end

end VPSP.P2NSRSFrozenGramProjection

#print axioms VPSP.P2NSRSFrozenGramProjection.isUnit_frozenResidualGram_of_submersion
#print axioms VPSP.P2NSRSFrozenGramProjection.continuous_frozenResidualGram
#print axioms VPSP.P2NSRSFrozenGramProjection.continuousAt_inverse_frozenResidualGram_at_base
#print axioms VPSP.P2NSRSFrozenGramProjection.continuousAt_frozenResidualKernelProjector_at_base
#print axioms VPSP.P2NSRSFrozenGramProjection.exists_pos_radius_frozenResidualKernelProjector_sub_norm_lt
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenResidualKernelProjector_eq_normal_starProjection_of_submersion
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenResidualKernelProjector_at_base_eq_original_normalProjection
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenResidualKernelProjector_eq_live_normalProjection_of_samePoint_kernel
#print axioms VPSP.P2NSRSFrozenGramProjection.ker_eq_of_apply_eq_zero_iff
#print axioms VPSP.P2NSRSFrozenGramProjection.frozenResidualKernelProjector_eq_live_normalProjection_of_apply_iff
