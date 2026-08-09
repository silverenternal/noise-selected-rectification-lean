import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Metric-cell extraction from strict differentiability

This is the small analytic atom used by the fixed-level NSR-S area route.  It
turns strict differentiability into one neighbourhood on which the *same*
two-point Taylor remainder estimate holds for every pair of points.  It does
not assert a Jacobian formula, an area formula, or a posterior limit.
-/

namespace VPSP.P2StrictDerivativeMetricCell

open Filter Topology

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A strict derivative produces a genuine metric cell: for each positive
tolerance, all secants in one neighbourhood share the linearisation-error
bound.  This is stronger than a one-point derivative estimate and is the
correct input for a later bi-Lipschitz comparison. -/
theorem HasStrictFDerivAt.exists_neighborhood_secant_remainder
    {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (h : HasStrictFDerivAt f f' x) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ U ∈ 𝓝 x, ∀ u ∈ U, ∀ v ∈ U,
      ‖f u - f v - f' (u - v)‖ ≤ delta * ‖u - v‖ := by
  have hlittle := h.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlittle
  rcases exists_nhds_square (hlittle hdelta) with ⟨U, hUopen, hx, hU⟩
  refine ⟨U, hUopen.mem_nhds hx, ?_⟩
  intro u hu v hv
  exact hU (Set.mk_mem_prod hu hv)

#print axioms VPSP.P2StrictDerivativeMetricCell.HasStrictFDerivAt.exists_neighborhood_secant_remainder
