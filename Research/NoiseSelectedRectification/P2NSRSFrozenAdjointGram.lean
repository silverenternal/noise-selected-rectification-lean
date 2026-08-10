import Research.NoiseSelectedRectification.P2NSRSFrozenSliceKernel
import Research.NoiseSelectedRectification.P1FiniteOutputNormalGram

/-!
# Fixed-codomain adjoint Gram field for an NSR-S frozen residual

The local rank certificate makes the frozen derivative a submersion onto the
fixed range at the selected cell centre.  This file records the corresponding
finite-dimensional adjoint Gram determinant on that *fixed* residual space.
It is a continuous scalar field, unlike a Borel pivot frame.  The later J2
step must still prove its exact equality with the intrinsic normal Gram
factor; this module deliberately establishes only the fixed-space continuity
needed for that comparison.
-/

namespace VPSP.P2NSRSFrozenAdjointGram

open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P1FiniteOutputNormalGram

noncomputable section

/-- The fixed-codomain Gram determinant of the frozen projected residual.
For a surjective frozen derivative `B_z`, this is the determinant of
`B_z B_z†` on the fixed residual range. -/
def frozenAdjointGramDet
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) : ℝ :=
  ((fderiv ℝ (derivativeRangeResidual f x) z) ∘L
    (fderiv ℝ (derivativeRangeResidual f x) z).adjoint).det

/-- The nonnegative square-root representative of the fixed-codomain
adjoint Gram determinant.  It is the norm determinant of the adjoint
frozen derivative; the later submersion lemma will identify it with the
intrinsic frozen normal Gram. -/
def frozenAdjointGramFactor
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) : ℝ :=
  √(frozenAdjointGramDet f x z)

/-- The determinant field is exactly the square of the rectangular volume
factor of the adjoint frozen derivative.  This is a fixed-domain
statement and therefore does not select a variable normal frame. -/
theorem frozenAdjointGramDet_eq_normalGramFactor_adjoint_sq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    frozenAdjointGramDet f x z =
      (normalGramFactor (fderiv ℝ (derivativeRangeResidual f x) z).adjoint) ^ 2 := by
  symm
  simpa [frozenAdjointGramDet] using
    (normalGramFactor_sq_eq_det_adjoint_comp
      (fderiv ℝ (derivativeRangeResidual f x) z).adjoint)

/-- The square-root representative is exactly the rectangular volume factor
of the adjoint frozen derivative. -/
theorem frozenAdjointGramFactor_eq_normalGramFactor_adjoint
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    frozenAdjointGramFactor f x z =
      normalGramFactor (fderiv ℝ (derivativeRangeResidual f x) z).adjoint := by
  rw [frozenAdjointGramFactor, frozenAdjointGramDet_eq_normalGramFactor_adjoint_sq]
  simpa [abs_of_nonneg (normalGramFactor_nonneg _)] using
    (Real.sqrt_sq_eq_abs
      (normalGramFactor (fderiv ℝ (derivativeRangeResidual f x) z).adjoint))

/-- At the selected base point, the fixed-codomain field is exactly the
frame-free residual Gram factor of the frozen residual.  This is an equality
of the two *fixed-residual* descriptions.  It deliberately does not identify
this factor with the normal factor of the varying original derivative away
from the base point. -/
theorem frozenAdjointGramFactor_eq_frozenResidualNormalGram
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    frozenAdjointGramFactor f x z =
      residualNormalGramFactor (fderiv ℝ (derivativeRangeResidual f x) z) := by
  rw [frozenAdjointGramFactor_eq_normalGramFactor_adjoint]
  rfl

/-- The selected frozen residual has a strictly positive fixed-codomain
adjoint Gram factor.  This uses the genuine range-selected submersion theorem
at the base point and therefore adds no separate Gram nondegeneracy axiom. -/
theorem frozenAdjointGramFactor_pos_at_base
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    0 < frozenAdjointGramFactor f x x := by
  rw [frozenAdjointGramFactor_eq_frozenResidualNormalGram]
  exact residualNormalGramFactor_pos_of_submersion
    (fderiv ℝ (derivativeRangeResidual f x) x)
    (derivativeRangeResidual_submersion f hf x)

/-- A surjective frozen derivative has strictly positive fixed-codomain
adjoint Gram factor.  This is the positive centre bound used before turning
an additive compact-cell modulus into a relative one. -/
theorem normalGramFactor_adjoint_pos_of_range_eq_top
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F) (hrange : B.toLinearMap.range = ⊤) :
    0 < normalGramFactor B.adjoint := by
  apply normalGramFactor_pos_of_injective
  apply LinearMap.ker_eq_bot.mp
  rw [← ContinuousLinearMap.adjoint_toLinearMap]
  rw [← B.toLinearMap.orthogonal_range, hrange]
  simp

/-- The frozen adjoint Gram determinant is continuous under the actual `C¹`
residual hypothesis.  Its proof uses only continuity of the derivative,
adjoint, composition, and the finite-dimensional determinant; no normal
frame, pseudoinverse, or rank-selection field is inserted. -/
theorem continuous_frozenAdjointGramDet
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    Continuous (frozenAdjointGramDet f x) := by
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
  have hcomp : Continuous (fun z =>
      (fderiv ℝ residual z) ∘L (fderiv ℝ residual z).adjoint) :=
    houter.clm_apply hadjoint
  exact ContinuousLinearMap.continuous_det.comp hcomp

/-- The fixed-codomain square-root Gram representative is continuous. -/
theorem continuous_frozenAdjointGramFactor
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    Continuous (frozenAdjointGramFactor f x) := by
  exact (continuous_frozenAdjointGramDet f hf x).sqrt

/-- Positivity of the frozen Gram factor persists on one genuine ambient
ball.  This is the finite-head lower-bound atom: its radius is derived from
continuity and the base submersion, rather than supplied as a conditioning
field. -/
theorem exists_pos_radius_frozenAdjointGramFactor_pos_on_ball
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      0 < frozenAdjointGramFactor f x z := by
  have hbase : 0 < frozenAdjointGramFactor f x x :=
    frozenAdjointGramFactor_pos_at_base f hf x
  have hcontinuous : ContinuousAt (fun z => frozenAdjointGramFactor f x z) x :=
    (continuous_frozenAdjointGramFactor f hf x).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcontinuous
    (frozenAdjointGramFactor f x x / 2) (half_pos hbase)
  refine ⟨r, hr, ?_⟩
  intro z hz
  have hlt : |frozenAdjointGramFactor f x z -
      frozenAdjointGramFactor f x x| <
      frozenAdjointGramFactor f x x / 2 := by
    simpa [Real.dist_eq] using hball hz
  have hlower : -(frozenAdjointGramFactor f x x / 2) <
      frozenAdjointGramFactor f x z - frozenAdjointGramFactor f x x :=
    (abs_lt.mp hlt).1
  linarith

/-- The preceding fixed-codomain determinant has an explicit local modulus:
every positive tolerance is met on a positive ambient ball.  The later
finite-head refinement applies this fact finitely many times; it does not use
a pointwise Borel selection as a substitute for continuity. -/
theorem exists_pos_radius_frozenAdjointGramDet_sub_lt
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r,
      |frozenAdjointGramDet f x z - frozenAdjointGramDet f x x| < delta := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
    (continuous_frozenAdjointGramDet f hf x).continuousAt delta hdelta
  refine ⟨r, hr, ?_⟩
  intro z hz
  simpa [Real.dist_eq] using hball hz

end

end VPSP.P2NSRSFrozenAdjointGram

#print axioms VPSP.P2NSRSFrozenAdjointGram.continuous_frozenAdjointGramDet
#print axioms VPSP.P2NSRSFrozenAdjointGram.frozenAdjointGramDet_eq_normalGramFactor_adjoint_sq
#print axioms VPSP.P2NSRSFrozenAdjointGram.frozenAdjointGramFactor_eq_normalGramFactor_adjoint
#print axioms VPSP.P2NSRSFrozenAdjointGram.frozenAdjointGramFactor_eq_frozenResidualNormalGram
#print axioms VPSP.P2NSRSFrozenAdjointGram.frozenAdjointGramFactor_pos_at_base
#print axioms VPSP.P2NSRSFrozenAdjointGram.exists_pos_radius_frozenAdjointGramFactor_pos_on_ball
#print axioms VPSP.P2NSRSFrozenAdjointGram.normalGramFactor_adjoint_pos_of_range_eq_top
#print axioms VPSP.P2NSRSFrozenAdjointGram.continuous_frozenAdjointGramFactor
#print axioms VPSP.P2NSRSFrozenAdjointGram.exists_pos_radius_frozenAdjointGramDet_sub_lt
