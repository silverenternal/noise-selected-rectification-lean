import Research.NoiseSelectedRectification.P2NSRSFixedNormalGram

/-!
# G2 local normal-Gram certificate

This is a deliberately small, fixed-domain atom for the nonlinear bridge.
It records the two facts needed before comparing a live normal Jacobian with
the frozen one: the frozen square-root Gram factor is nonnegative, and its
square is exactly the Gram determinant.  No area/coarea theorem or global
allocation is asserted here.
-/

namespace VPSP.P2G2LocalNormalGramCertificate

open VPSP.P2NSRSFixedNormalGram
open VPSP.P1RectangularNormalGram

noncomputable section

theorem fixedNormalGramFactor_nonneg
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    0 ≤ fixedNormalGramFactor f x z := by
  unfold fixedNormalGramFactor
  exact Real.sqrt_nonneg _

theorem fixedNormalGramFactor_sq_eq_fixedNormalGramDet
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x z : E) :
    fixedNormalGramFactor f x z ^ 2 = fixedNormalGramDet f x z := by
  rw [fixedNormalGramFactor_eq_normalGramFactor]
  simpa [fixedNormalGramDet] using
    (normalGramFactor_sq_eq_det_adjoint_comp
      (fixedNormalRestriction f x z))

end

end VPSP.P2G2LocalNormalGramCertificate

#print axioms VPSP.P2G2LocalNormalGramCertificate.fixedNormalGramFactor_nonneg
#print axioms VPSP.P2G2LocalNormalGramCertificate.fixedNormalGramFactor_sq_eq_fixedNormalGramDet
