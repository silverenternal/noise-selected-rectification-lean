import Research.NoiseSelectedRectification.P2NSRSFrozenSliceKernel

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
#print axioms VPSP.P2NSRSFrozenAdjointGram.exists_pos_radius_frozenAdjointGramDet_sub_lt
