import Mathlib

/-! Scalar parameter conversion for the active R7 manuscript. -/
namespace VPSP.R7ManuscriptEpsilonLogParameter20260924

/-- If the manuscript parameter is `L = log (1 / epsilon)`, its literal
exponential scale is `epsilon`. -/
theorem exp_neg_log_inv_eq (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    Real.exp (-Real.log (1 / epsilon)) = epsilon := by
  rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / epsilon)]
  field_simp

end VPSP.R7ManuscriptEpsilonLogParameter20260924
#print axioms VPSP.R7ManuscriptEpsilonLogParameter20260924.exp_neg_log_inv_eq
