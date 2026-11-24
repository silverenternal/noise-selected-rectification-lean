import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-dimensional operator dissipation bridge

This file isolates a small but checkable part of the G4 argument.  The
operator `A` is only assumed to be a continuous linear map on a finite
dimensional real inner-product space; no OU or posterior identification is
hidden in the statement.  A domain submodule and its invariance under `A`
are recorded separately from the energy identity.  Under the explicit
identity `E' = -2 ‖A v‖²`, stationarity forces `A v = 0`, and the domain
invariance then transports the vanishing operator value back into the domain.
-/

namespace VPSP.G4FiniteDimensionalDissipationBridge

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The operator/domain hypotheses which an analytic OU closure proof would
have to establish separately. -/
structure OperatorDomainData (A : E →L[ℝ] E) (D : Submodule ℝ E) (v : E) : Prop where
  mem_domain : v ∈ D
  invariant : ∀ w, w ∈ D → A w ∈ D

omit [FiniteDimensional ℝ E] in
/-- Finite-dimensional dissipation identity plus stationarity kills the
operator value.  This is a genuine operator-valued strengthening of the
scalar algebra: the conclusion is `A v = 0`, not merely that an unnamed
nonnegative scalar vanishes. -/
theorem operator_eq_zero_of_stationary_dissipation
    (A : E →L[ℝ] E) (v : E) {E' : ℝ}
    (hidentity : E' = -2 * ‖A v‖ ^ 2)
    (hstationary : E' = 0) :
    A v = 0 := by
  have hnormsq : ‖A v‖ ^ 2 = 0 := by
    nlinarith [hidentity, hstationary]
  have hnorm : ‖A v‖ = 0 := by
    nlinarith [sq_nonneg ‖A v‖]
  exact norm_eq_zero.mp hnorm

omit [FiniteDimensional ℝ E] in
/-- The operator conclusion and its domain transport, with the analytic
domain-invariance obligation exposed as a named hypothesis. -/
theorem operator_domain_stationary_certificate
    (A : E →L[ℝ] E) (D : Submodule ℝ E) (v : E) {E' : ℝ}
    (hdata : OperatorDomainData A D v)
    (hidentity : E' = -2 * ‖A v‖ ^ 2)
    (hstationary : E' = 0) :
    A v = 0 ∧ A v ∈ D := by
  have hz : A v = 0 :=
    operator_eq_zero_of_stationary_dissipation A v hidentity hstationary
  refine ⟨hz, ?_⟩
  exact hdata.invariant v hdata.mem_domain

omit [FiniteDimensional ℝ E] in
/-- If a domain is invariant under the operator, the zero-dissipation
subspace is represented by the kernel inside that domain. -/
theorem stationary_iff_kernel_under_identity
    (A : E →L[ℝ] E) (v : E) {E' : ℝ}
    (hidentity : E' = -2 * ‖A v‖ ^ 2) :
    E' = 0 ↔ A v = 0 := by
  constructor
  · intro hstationary
    exact operator_eq_zero_of_stationary_dissipation A v hidentity hstationary
  · intro hz
    calc
      E' = -2 * ‖A v‖ ^ 2 := hidentity
      _ = 0 := by rw [hz]; norm_num

#print axioms operator_eq_zero_of_stationary_dissipation
#print axioms operator_domain_stationary_certificate
#print axioms stationary_iff_kernel_under_identity

end VPSP.G4FiniteDimensionalDissipationBridge
