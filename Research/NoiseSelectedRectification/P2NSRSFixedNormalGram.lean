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

end

end VPSP.P2NSRSFixedNormalGram

#print axioms VPSP.P2NSRSFixedNormalGram.fixedNormalGramFactor_eq_normalGramFactor
#print axioms VPSP.P2NSRSFixedNormalGram.fixedNormalGramFactor_at_base
#print axioms VPSP.P2NSRSFixedNormalGram.submersionNormalSpace_eq_of_fderiv_ker_eq
#print axioms VPSP.P2NSRSFixedNormalGram.fixedNormalGramFactor_eq_liveNormalGram_of_fderiv_ker_eq
#print axioms VPSP.P2NSRSFixedNormalGram.continuous_fixedNormalGramDet
#print axioms VPSP.P2NSRSFixedNormalGram.continuous_fixedNormalGramFactor
#print axioms VPSP.P2NSRSFixedNormalGram.exists_pos_radius_fixedNormalGramFactor_pos_on_ball
#print axioms VPSP.P2NSRSFixedNormalGram.exists_pos_radius_fixedNormalRestriction_injective_on_ball
