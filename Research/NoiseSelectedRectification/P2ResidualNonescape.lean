import Research.NoiseSelectedRectification.P2NearLevelGapCounterexample

/-!
# Residual-side near-level nonescape

This file isolates one indispensable P2-G0 hypothesis as a reusable
finite-dimensional residual statement.  It deliberately contains no chart
enumeration, summability certificate, posterior density, or coarea input.
The only conclusion is the literal energy barrier on the physical cemetery.

The final theorem class will combine this object with independently derived
normal geometry and incidence data.  Keeping this implication separate makes
the `Q(x,y)` counterexample a direct falsification of an F-side field rather
than an after-the-fact posterior pathology.
-/

namespace VPSP.P2ResidualNonescape

open Set
open VPSP.P2NearLevelGapCounterexample

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup Y]

/-- A residual map together with one literal allocated physical region.  The
near-level condition says that every sufficiently small residual is already
captured by that region.  It is a condition on `forward`, `target`, and the
actual set `allocated`; it does not presuppose any probability law. -/
structure ResidualNonescapeData (X Y : Type*)
    [NormedAddCommGroup Y] where
  forward : X → Y
  target : Y
  allocated : Set X
  level : ℝ
  level_pos : 0 < level
  near_level_captured : ∀ x : X, ‖forward x - target‖ < level → x ∈ allocated

/-- Outside the literal allocation, the residual has a positive gap.  This is
the contrapositive of near-level capture, but naming it is important: later
Gaussian likelihood estimates use exactly this F-side lower bound. -/
theorem residual_norm_lower_bound_outside
    (data : ResidualNonescapeData X Y) {x : X} (hx : x ∉ data.allocated) :
    data.level ≤ ‖data.forward x - data.target‖ := by
  apply le_of_not_gt
  intro hsmall
  exact hx (data.near_level_captured x hsmall)

/-- Squaring preserves the residual barrier needed by Gaussian energy
estimates.  No sign convention about a likelihood exponent is hidden here. -/
theorem residual_sq_lower_bound_outside
    (data : ResidualNonescapeData X Y) {x : X} (hx : x ∉ data.allocated) :
    data.level ^ 2 ≤ ‖data.forward x - data.target‖ ^ 2 := by
  exact (sq_le_sq₀ data.level_pos.le (norm_nonneg _)).mpr
    (residual_norm_lower_bound_outside data hx)

/-- The one-sheet `Q` residual cannot satisfy this P2-G0 field when the
physical allocation is any fixed strip of width at most one.  Thus uniform
regularity of the literal zero fibre cannot replace near-level nonescape. -/
theorem gapOnly_no_nonescapeData_for_normalStrip {rho : ℝ} (hrho : rho ≤ 1) :
    ¬ ∃ data : ResidualNonescapeData (ℝ × ℝ) ℝ,
      (∀ p, data.forward p = gapOnlyForward p) ∧ data.target = 0 ∧
        data.allocated = gapOnlyNormalStrip rho := by
  rintro ⟨data, hforward, htarget, hallocated⟩
  apply no_positive_residual_gap_outside_gapOnlyNormalStrip hrho
  refine ⟨data.level, data.level_pos, ?_⟩
  intro p hp
  have houtside : p ∉ data.allocated := by simpa [hallocated] using hp
  have hgap := residual_norm_lower_bound_outside data houtside
  rw [hforward p, htarget, sub_zero, Real.norm_eq_abs] at hgap
  exact hgap

end

end VPSP.P2ResidualNonescape

#print axioms VPSP.P2ResidualNonescape.residual_norm_lower_bound_outside
#print axioms VPSP.P2ResidualNonescape.residual_sq_lower_bound_outside
#print axioms VPSP.P2ResidualNonescape.gapOnly_no_nonescapeData_for_normalStrip
