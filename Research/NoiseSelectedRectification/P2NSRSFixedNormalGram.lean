import Research.NoiseSelectedRectification.P2NSRSFrozenSliceKernel

/-!
# Fixed-domain normal Gram fields for the NSR-S rank-stable neighbourhood

The local kernel theorem makes it possible to keep the normal domain at the
selected point while the derivative varies. This file is the resulting
coordinate-free continuity bridge. It does not use a pivot frame or a
pseudoinverse: the fixed domain is the actual orthogonal complement of the
base derivative kernel.
-/

namespace VPSP.P2NSRSFixedNormalGram

open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram

noncomputable section

/-- Restrict the live derivative at z to the intrinsic normal space at the
selected base x. The domain is fixed even though the derivative is not. -/
def fixedNormalRestriction
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    submersionNormalSpace f x →L[ℝ] F :=
  (fderiv ℝ f z).comp (submersionNormalSpace f x).subtypeL

/-- Orthogonally project the fixed base normal space onto the live normal
space. Its volume factor is the sole geometric correction between the fixed
and live normal Gram factors. -/
def baseToLiveNormalProjection
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    submersionNormalSpace f x →L[ℝ] submersionNormalSpace f z :=
  (submersionNormalSpace f z).orthogonalProjectionOnto.comp
    (submersionNormalSpace f x).subtypeL

/-- The live derivative on the fixed base normal space factors exactly through
the live normal restriction and the base-to-live orthogonal projection. -/
theorem fixedNormalRestriction_eq_liveNormalRestriction_comp_baseToLiveProjection
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    fixedNormalRestriction f x z =
      (submersionNormalRestriction f z).comp (baseToLiveNormalProjection f x z) := by
  apply ContinuousLinearMap.ext
  intro n
  have horthogonal :
      (n : E) -
        ((submersionNormalSpace f z).orthogonalProjectionOnto (n : E) : E) ∈
        (submersionNormalSpace f z)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal
      (K := submersionNormalSpace f z) (n : E)
  have hkernel :
      (n : E) -
        ((submersionNormalSpace f z).orthogonalProjectionOnto (n : E) : E) ∈
        (fderiv ℝ f z).toLinearMap.ker := by
    simpa [submersionNormalSpace, canonicalNormalSpace,
      Submodule.orthogonal_orthogonal] using horthogonal
  change (fderiv ℝ f z) (n : E) =
    (fderiv ℝ f z)
      ((submersionNormalSpace f z).orthogonalProjectionOnto (n : E) : E)
  have hzero :
      (fderiv ℝ f z)
        ((n : E) -
          ((submersionNormalSpace f z).orthogonalProjectionOnto (n : E) : E)) = 0 :=
    hkernel
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- The fixed-domain normal Gram determinant. -/
def fixedNormalGramDet
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) : ℝ :=
  ((fixedNormalRestriction f x z).adjoint ∘L fixedNormalRestriction f x z).det

/-- The nonnegative fixed-domain normal Gram factor. -/
def fixedNormalGramFactor
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) : ℝ :=
  √(fixedNormalGramDet f x z)

/-- The square-root field is exactly the rectangular normal Gram factor of
the fixed-domain live derivative. -/
theorem fixedNormalGramFactor_eq_normalGramFactor
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    fixedNormalGramFactor f x z =
      normalGramFactor (fixedNormalRestriction f x z) := by
  rw [fixedNormalGramFactor, fixedNormalGramDet,
    ← normalGramFactor_sq_eq_det_adjoint_comp]
  simpa [abs_of_nonneg (normalGramFactor_nonneg _)] using
    (Real.sqrt_sq_eq_abs (normalGramFactor (fixedNormalRestriction f x z)))

/-- At the base, the fixed-domain restriction is literally the intrinsic
normal restriction. -/
theorem fixedNormalRestriction_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x : E) :
    fixedNormalRestriction f x x = submersionNormalRestriction f x := by
  rfl

/-- Consequently the fixed normal factor starts at the live intrinsic
normal factor, with no normal-coordinate change of variables. -/
theorem fixedNormalGramFactor_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x : E) :
    fixedNormalGramFactor f x x =
      normalGramFactor (submersionNormalRestriction f x) := by
  rw [fixedNormalGramFactor_eq_normalGramFactor, fixedNormalRestriction_at_base]

/-- Kernel equality gives equality of the corresponding intrinsic normal
spaces by taking orthogonal complements. -/
theorem submersionNormalSpace_eq_of_fderiv_ker_eq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hker : (fderiv ℝ f x).toLinearMap.ker =
      (fderiv ℝ f z).toLinearMap.ker) :
    submersionNormalSpace f x = submersionNormalSpace f z := by
  unfold submersionNormalSpace canonicalNormalSpace
  exact congrArg (fun K : Submodule ℝ E => Kᗮ) hker

/-- Equality of derivative-range dimensions gives equality of intrinsic
normal-space dimensions, through the adjoint-range characterization. -/
theorem finrank_submersionNormalSpace_eq_of_fderiv_range_eq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hrange : Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range =
      Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range) :
    Module.finrank ℝ (submersionNormalSpace f x) =
      Module.finrank ℝ (submersionNormalSpace f z) := by
  rw [submersionNormalSpace, canonicalNormalSpace_eq_adjoint_range,
    submersionNormalSpace, canonicalNormalSpace_eq_adjoint_range]
  calc
    Module.finrank ℝ (LinearMap.adjoint (fderiv ℝ f x).toLinearMap).range =
        Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range :=
      LinearMap.finrank_range_adjoint (fderiv ℝ f x).toLinearMap
    _ = Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range := hrange
    _ = Module.finrank ℝ (LinearMap.adjoint (fderiv ℝ f z).toLinearMap).range :=
      (LinearMap.finrank_range_adjoint (fderiv ℝ f z).toLinearMap).symm

/-- Under local rank stability, the fixed and live normal Gram factors differ
by exactly the volume factor of the base-to-live orthogonal projection. -/
theorem fixedNormalGramFactor_eq_liveNormalGram_mul_baseToLiveNormalProjection
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hrange : Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range =
      Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range) :
    fixedNormalGramFactor f x z =
      normalGramFactor (submersionNormalRestriction f z) *
        normalGramFactor (baseToLiveNormalProjection f x z) := by
  rw [fixedNormalGramFactor_eq_normalGramFactor,
    fixedNormalRestriction_eq_liveNormalRestriction_comp_baseToLiveProjection]
  change ((submersionNormalRestriction f z).toLinearMap.comp
      (baseToLiveNormalProjection f x z).toLinearMap).normDet =
    (submersionNormalRestriction f z).toLinearMap.normDet *
      (baseToLiveNormalProjection f x z).toLinearMap.normDet
  exact LinearMap.normDet_comp_of_finrank_eq
    (baseToLiveNormalProjection f x z).toLinearMap
    (submersionNormalRestriction f z).toLinearMap
    (finrank_submersionNormalSpace_eq_of_fderiv_range_eq f x z hrange)

/-- At the selected base the base-to-live normal projection is the identity. -/
theorem baseToLiveNormalProjection_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x : E) :
    baseToLiveNormalProjection f x x =
      ContinuousLinearMap.id ℝ (submersionNormalSpace f x) := by
  apply ContinuousLinearMap.ext
  intro n
  apply Subtype.ext
  change ((submersionNormalSpace f x).orthogonalProjectionOnto (n : E) : E) = n
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self n)

/-- The angular correction has unit volume at the selected base. -/
theorem normalGramFactor_baseToLiveNormalProjection_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x : E) :
    normalGramFactor (baseToLiveNormalProjection f x x) = 1 := by
  rw [baseToLiveNormalProjection_at_base]
  simp [normalGramFactor]

/-- The base-to-live projection is injective whenever the fixed base normal
space meets the live kernel only at zero. -/
theorem baseToLiveNormalProjection_injective_of_normalSpace_inf_fderivKer_eq_bot
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hinf : submersionNormalSpace f x ⊓ (fderiv ℝ f z).toLinearMap.ker = ⊥) :
    Function.Injective (baseToLiveNormalProjection f x z) := by
  intro u v huv
  apply Subtype.ext
  have hzero : baseToLiveNormalProjection f x z (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hkernel :
      ((u : E) - (v : E)) ∈ (fderiv ℝ f z).toLinearMap.ker := by
    have horthogonal :
        ((u : E) - (v : E)) ∈ (submersionNormalSpace f z)ᗮ :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hzero)
    simpa [submersionNormalSpace, canonicalNormalSpace,
      Submodule.orthogonal_orthogonal] using horthogonal
  have hnormal : ((u : E) - (v : E)) ∈ submersionNormalSpace f x :=
    sub_mem u.property v.property
  have hboth : ((u : E) - (v : E)) ∈
      submersionNormalSpace f x ⊓ (fderiv ℝ f z).toLinearMap.ker :=
    ⟨hnormal, hkernel⟩
  have hzero_difference : (u : E) - (v : E) = 0 := by
    have : ((u : E) - (v : E)) ∈ (⊥ : Submodule ℝ E) := by
      rw [← hinf]
      exact hboth
    simpa using this
  exact sub_eq_zero.mp hzero_difference

/-- On the derived transverse/rank-stable neighbourhood, the projection
correction has strictly positive normal Gram factor. -/
theorem normalGramFactor_baseToLiveNormalProjection_pos_of_transverse
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hinf : submersionNormalSpace f x ⊓ (fderiv ℝ f z).toLinearMap.ker = ⊥) :
    0 < normalGramFactor (baseToLiveNormalProjection f x z) :=
  normalGramFactor_pos_of_injective _ <|
    baseToLiveNormalProjection_injective_of_normalSpace_inf_fderivKer_eq_bot f x z hinf

/-- On a kernel-stable cell, the fixed-domain factor is the genuine live
intrinsic normal factor. The transport is the canonical isometry between two
equal subspaces, so no frame or arbitrary linear equivalence is introduced. -/
theorem fixedNormalGramFactor_eq_liveNormalGram_of_fderiv_ker_eq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hker : (fderiv ℝ f x).toLinearMap.ker =
      (fderiv ℝ f z).toLinearMap.ker) :
    fixedNormalGramFactor f x z =
      normalGramFactor (submersionNormalRestriction f z) := by
  rw [fixedNormalGramFactor_eq_normalGramFactor]
  let hnormal : submersionNormalSpace f x = submersionNormalSpace f z :=
    submersionNormalSpace_eq_of_fderiv_ker_eq f x z hker
  let e := LinearIsometryEquiv.ofEq (submersionNormalSpace f x)
    (submersionNormalSpace f z) hnormal
  have hmap : fixedNormalRestriction f x z =
      (submersionNormalRestriction f z).comp e.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    change (fderiv ℝ f z) (u : E) =
      (fderiv ℝ f z) ((e u : submersionNormalSpace f z) : E)
    simp [e]
  rw [hmap]
  change ((submersionNormalRestriction f z).toLinearMap.comp e.toLinearMap).normDet =
    (submersionNormalRestriction f z).toLinearMap.normDet
  have hdim : Module.finrank ℝ (submersionNormalSpace f x) =
      Module.finrank ℝ (submersionNormalSpace f z) :=
    e.toLinearEquiv.finrank_eq
  rw [LinearMap.normDet_comp_of_finrank_eq e.toLinearMap
    (submersionNormalRestriction f z).toLinearMap hdim]
  have he : e.toLinearMap.normDet = 1 :=
    e.toLinearIsometry.normDet_eq_one
  rw [he, mul_one]

/-- The fixed-domain Gram determinant is continuous under the actual C1
residual hypothesis. -/
theorem continuous_fixedNormalGramDet
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    Continuous (fixedNormalGramDet f x) := by
  have hderiv : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by norm_num)
  have hfixed : Continuous (fixedNormalRestriction f x) :=
    by
      change Continuous (fun z =>
        (fderiv ℝ f z).comp (submersionNormalSpace f x).subtypeL)
      have houter : Continuous (fun z =>
          (ContinuousLinearMap.compL ℝ (submersionNormalSpace f x) E F)
            (fderiv ℝ f z)) :=
        (ContinuousLinearMap.compL ℝ (submersionNormalSpace f x) E F).continuous.comp hderiv
      exact houter.clm_apply continuous_const
  have hadjoint : Continuous (fun z => (fixedNormalRestriction f x z).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hfixed
  have hcomp : Continuous (fun z =>
      (fixedNormalRestriction f x z).adjoint ∘L fixedNormalRestriction f x z) :=
    by
      have houter : Continuous (fun z =>
          (ContinuousLinearMap.compL ℝ (submersionNormalSpace f x) F
            (submersionNormalSpace f x))
              (fixedNormalRestriction f x z).adjoint) :=
        (ContinuousLinearMap.compL ℝ (submersionNormalSpace f x) F
          (submersionNormalSpace f x)).continuous.comp hadjoint
      exact houter.clm_apply hfixed
  exact ContinuousLinearMap.continuous_det.comp hcomp

/-- The fixed-domain normal Gram factor is continuous. It is the stable
reference field for a later normal-subspace comparison. The conditional
equality above may be used only where equal derivative kernels have actually
been proved; constant rank alone does not justify that substitution. -/
theorem continuous_fixedNormalGramFactor
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    Continuous (fixedNormalGramFactor f x) := by
  exact (continuous_fixedNormalGramDet f hf x).sqrt

/-- The fixed normal factor remains positive on one actual ambient ball.
This is a transversality statement, not an assertion that the live kernel is
constant: it says that the base normal space stays complementary to the
varying kernel. -/
theorem exists_pos_radius_fixedNormalGramFactor_pos_on_ball
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      0 < fixedNormalGramFactor f x z := by
  have hbase : 0 < fixedNormalGramFactor f x x := by
    rw [fixedNormalGramFactor_at_base]
    exact normalGramFactor_submersionNormalRestriction_pos f x
  have hcontinuous : ContinuousAt (fun z => fixedNormalGramFactor f x z) x :=
    (continuous_fixedNormalGramFactor f hf x).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcontinuous
    (fixedNormalGramFactor f x x / 2) (half_pos hbase)
  refine ⟨r, hr, ?_⟩
  intro z hz
  have hlt : |fixedNormalGramFactor f x z - fixedNormalGramFactor f x x| <
      fixedNormalGramFactor f x x / 2 := by
    simpa [Real.dist_eq] using hball hz
  have hlower : -(fixedNormalGramFactor f x x / 2) <
      fixedNormalGramFactor f x z - fixedNormalGramFactor f x x :=
    (abs_lt.mp hlt).1
  linarith

/-- On the same type of derived neighbourhood, the live derivative restricted
to the base normal space is injective. Thus the fixed normal space is
transverse to the live kernel. -/
theorem exists_pos_radius_fixedNormalRestriction_injective_on_ball
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      Function.Injective (fixedNormalRestriction f x z) := by
  obtain ⟨r, hr, hpos⟩ :=
    exists_pos_radius_fixedNormalGramFactor_pos_on_ball f hf x
  refine ⟨r, hr, ?_⟩
  intro z hz
  have hfactor : normalGramFactor (fixedNormalRestriction f x z) ≠ 0 := by
    rw [← fixedNormalGramFactor_eq_normalGramFactor]
    exact ne_of_gt (hpos z hz)
  have hker : (fixedNormalRestriction f x z).toLinearMap.ker = ⊥ := by
    by_contra hne
    have hzero : (fixedNormalRestriction f x z).toLinearMap.normDet = 0 :=
      LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hne
    apply hfactor
    simpa [normalGramFactor] using hzero
  exact LinearMap.ker_eq_bot.mp hker

/-- Injectivity of the live derivative on the fixed base normal space is
equivalent to transverse intersection with its live kernel in the direction
needed below. -/
theorem normalSpace_inf_fderivKer_eq_bot_of_fixedNormalRestriction_injective
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hinjective : Function.Injective (fixedNormalRestriction f x z)) :
    submersionNormalSpace f x ⊓ (fderiv ℝ f z).toLinearMap.ker = ⊥ := by
  apply le_bot_iff.mp
  intro u hu
  have hnormal : u ∈ submersionNormalSpace f x := hu.1
  have hkernel : (fderiv ℝ f z) u = 0 := hu.2
  have hrestricted : fixedNormalRestriction f x z ⟨u, hnormal⟩ = 0 := by
    exact hkernel
  have hsubtype : (⟨u, hnormal⟩ : submersionNormalSpace f x) = 0 := by
    apply hinjective
    simpa using hrestricted
  simpa using congrArg Subtype.val hsubtype

/-- The derived transversality ball has trivial intersection between the
fixed base normal space and every live derivative kernel. -/
theorem exists_pos_radius_normalSpace_inf_fderivKer_eq_bot_on_ball
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      submersionNormalSpace f x ⊓ (fderiv ℝ f z).toLinearMap.ker = ⊥ := by
  obtain ⟨r, hr, hinjective⟩ :=
    exists_pos_radius_fixedNormalRestriction_injective_on_ball f hf x
  refine ⟨r, hr, ?_⟩
  intro z hz
  exact normalSpace_inf_fderivKer_eq_bot_of_fixedNormalRestriction_injective f x z
    (hinjective z hz)

/-- The dimension-stable transverse pair is a genuine direct-sum
decomposition of the ambient space. This is the linear normal-graph
prerequisite: the fixed base normal space complements the live kernel even
though the kernel itself need not be constant. -/
theorem normalSpace_sup_fderivKer_eq_top_of_transverse_of_finrank_range_eq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E)
    (hinf : submersionNormalSpace f x ⊓ (fderiv ℝ f z).toLinearMap.ker = ⊥)
    (hrange : Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range =
      Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range) :
    submersionNormalSpace f x ⊔ (fderiv ℝ f z).toLinearMap.ker = ⊤ := by
  have hnormal_rank : Module.finrank ℝ (submersionNormalSpace f x) =
      Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range := by
    rw [submersionNormalSpace, canonicalNormalSpace_eq_adjoint_range]
    simpa using LinearMap.finrank_range_adjoint (fderiv ℝ f x).toLinearMap
  have hsum : Module.finrank ℝ E =
      Module.finrank ℝ (submersionNormalSpace f x) +
        Module.finrank ℝ (fderiv ℝ f z).toLinearMap.ker := by
    calc
      Module.finrank ℝ E =
          Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range +
            Module.finrank ℝ (fderiv ℝ f z).toLinearMap.ker :=
        (LinearMap.finrank_range_add_finrank_ker (fderiv ℝ f z).toLinearMap).symm
      _ = Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range +
            Module.finrank ℝ (fderiv ℝ f z).toLinearMap.ker := by rw [hrange]
      _ = Module.finrank ℝ (submersionNormalSpace f x) +
            Module.finrank ℝ (fderiv ℝ f z).toLinearMap.ker := by rw [hnormal_rank]
  apply Submodule.eq_top_of_disjoint
    (submersionNormalSpace f x) (fderiv ℝ f z).toLinearMap.ker
  · exact Nat.le_of_eq hsum
  · rw [disjoint_iff]
    exact hinf

/-- If the derivative rank is locally constant, the derived transversality
ball can be refined to a ball on which the fixed base normal space is a
complement of every live kernel. This is the exact finite-dimensional
normal-graph condition; it does not impose kernel constancy. -/
theorem exists_pos_radius_normalSpace_sup_fderivKer_eq_top_on_ball
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hrank : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range =
        Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      submersionNormalSpace f x ⊔ (fderiv ℝ f z).toLinearMap.ker = ⊤ := by
  obtain ⟨r_transverse, hr_transverse, htransverse⟩ :=
    exists_pos_radius_normalSpace_inf_fderivKer_eq_bot_on_ball f hf x
  obtain ⟨r_rank, hr_rank, hrank_ball⟩ := hrank
  refine ⟨min r_transverse r_rank, lt_min hr_transverse hr_rank, ?_⟩
  intro z hz
  have hz_transverse : z ∈ Metric.ball x r_transverse :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hz (min_le_left _ _))
  have hz_rank : z ∈ Metric.ball x r_rank :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hz (min_le_right _ _))
  apply normalSpace_sup_fderivKer_eq_top_of_transverse_of_finrank_range_eq f x z
  · exact htransverse z hz_transverse
  · exact (hrank_ball z hz_rank).symm

end

end VPSP.P2NSRSFixedNormalGram

#print axioms VPSP.P2NSRSFixedNormalGram.fixedNormalGramFactor_eq_normalGramFactor
#print axioms VPSP.P2NSRSFixedNormalGram.fixedNormalGramFactor_at_base
#print axioms VPSP.P2NSRSFixedNormalGram.submersionNormalSpace_eq_of_fderiv_ker_eq
#print axioms VPSP.P2NSRSFixedNormalGram.finrank_submersionNormalSpace_eq_of_fderiv_range_eq
#print axioms VPSP.P2NSRSFixedNormalGram.fixedNormalGramFactor_eq_liveNormalGram_mul_baseToLiveNormalProjection
#print axioms VPSP.P2NSRSFixedNormalGram.baseToLiveNormalProjection_at_base
#print axioms VPSP.P2NSRSFixedNormalGram.normalGramFactor_baseToLiveNormalProjection_at_base
#print axioms VPSP.P2NSRSFixedNormalGram.baseToLiveNormalProjection_injective_of_normalSpace_inf_fderivKer_eq_bot
#print axioms VPSP.P2NSRSFixedNormalGram.normalGramFactor_baseToLiveNormalProjection_pos_of_transverse
#print axioms VPSP.P2NSRSFixedNormalGram.fixedNormalGramFactor_eq_liveNormalGram_of_fderiv_ker_eq
#print axioms VPSP.P2NSRSFixedNormalGram.continuous_fixedNormalGramDet
#print axioms VPSP.P2NSRSFixedNormalGram.continuous_fixedNormalGramFactor
#print axioms VPSP.P2NSRSFixedNormalGram.exists_pos_radius_fixedNormalGramFactor_pos_on_ball
#print axioms VPSP.P2NSRSFixedNormalGram.exists_pos_radius_fixedNormalRestriction_injective_on_ball
#print axioms VPSP.P2NSRSFixedNormalGram.normalSpace_inf_fderivKer_eq_bot_of_fixedNormalRestriction_injective
#print axioms VPSP.P2NSRSFixedNormalGram.exists_pos_radius_normalSpace_inf_fderivKer_eq_bot_on_ball
#print axioms VPSP.P2NSRSFixedNormalGram.normalSpace_sup_fderivKer_eq_top_of_transverse_of_finrank_range_eq
#print axioms VPSP.P2NSRSFixedNormalGram.exists_pos_radius_normalSpace_sup_fderivKer_eq_top_on_ball
