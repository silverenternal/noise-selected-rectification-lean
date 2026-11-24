import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelIntegrability20260924

/-!
# Measurability and integrability of a selected-contact R4 weight

For fixed scalar parameters, the selector takes only the two contact values
`0` and `L`.  Consequently `y ↦ ρ (δ * nearestContact L y)` is Borel
measurable and bounded even when no global regularity of `ρ` is assumed.
This file proves only that local analytic middleware for the literal algebraic
kernel; it does not prove a selected-contact comparison, a normalized law,
TV convergence, or manuscript display (14).
-/

namespace VPSP.R4BranchSelectedWeightIntegrability20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedAlgebraicKernelIntegrability20260924

/-- The scalar branch-selected contact weight.  The physical selected contact
is `δ * nearestContact L y`, so its two possible values are `0` and `δ * L`. -/
def selectedContactWeight (ρ : ℝ → ℝ) (δ L y : ℝ) : ℝ :=
  ρ (δ * nearestContact L y)

private theorem measurableSet_selects_zero (L : ℝ) :
    MeasurableSet {y : ℝ | |y| ≤ |y - L|} := by
  exact measurableSet_le (measurable_abs.comp measurable_id)
    (measurable_abs.comp (measurable_id.sub measurable_const))

/-- No regularity assumption on `ρ` is necessary: at fixed `δ,L`, the
selected-contact weight is a measurable two-valued function. -/
theorem measurable_selectedContactWeight (ρ : ℝ → ℝ) (δ L : ℝ) :
    Measurable (selectedContactWeight ρ δ L) := by
  have hite : Measurable (fun y : ℝ =>
      if |y| ≤ |y - L| then ρ 0 else ρ (δ * L)) :=
    Measurable.ite (measurableSet_selects_zero L) measurable_const measurable_const
  convert hite using 1
  funext y
  unfold selectedContactWeight nearestContact
  split_ifs with hy
  · congr 1
    ring
  · rfl

/-- If the two selected physical contact values are nonnegative, the weight is
nonnegative everywhere. -/
theorem selectedContactWeight_nonneg {ρ : ℝ → ℝ} {δ L : ℝ}
    (hzero : 0 ≤ ρ 0) (hcontact : 0 ≤ ρ (δ * L)) (y : ℝ) :
    0 ≤ selectedContactWeight ρ δ L y := by
  unfold selectedContactWeight nearestContact
  split_ifs with hy
  · simpa using hzero
  · exact hcontact

/-- A bound at the two possible physical contacts bounds the selected weight
at every coordinate. -/
theorem selectedContactWeight_le_of_contactValue_bounds {ρ : ℝ → ℝ} {δ L M : ℝ}
    (hzero : ρ 0 ≤ M) (hcontact : ρ (δ * L) ≤ M) (y : ℝ) :
    selectedContactWeight ρ δ L y ≤ M := by
  unfold selectedContactWeight nearestContact
  split_ifs with hy
  · simpa using hzero
  · exact hcontact

/-- The selected weight times the literal algebraic R4 kernel is integrable.
This needs only positive contact orders: the two fixed real contact values of
`ρ` automatically have a finite maximum absolute value. -/
theorem integrable_selectedContactWeight_mul_h {ρ : ℝ → ℝ} {δ L : ℝ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    Integrable (fun y : ℝ => selectedContactWeight ρ δ L y * h m n L y) volume := by
  refine (integrable_h hm hn L).bdd_mul
    (measurable_selectedContactWeight ρ δ L).aestronglyMeasurable
    (c := max ‖ρ 0‖ ‖ρ (δ * L)‖) ?_
  filter_upwards with y
  unfold selectedContactWeight nearestContact
  split_ifs with hy
  · simpa using le_max_left ‖ρ 0‖ ‖ρ (δ * L)‖
  · exact le_max_right ‖ρ 0‖ ‖ρ (δ * L)‖

/-- The same integrability conclusion under an explicit nonnegative bounded
contact-value interface.  This is the form intended for later selected-branch
arguments, while the preceding theorem records the weaker analytic fact. -/
theorem integrable_selectedContactWeight_mul_h_of_nonneg_bounded_contactValues
    {ρ : ℝ → ℝ} {δ L M : ℝ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (_hzero_nonneg : 0 ≤ ρ 0) (_hzero_le : ρ 0 ≤ M)
    (_hcontact_nonneg : 0 ≤ ρ (δ * L)) (_hcontact_le : ρ (δ * L) ≤ M) :
    Integrable (fun y : ℝ => selectedContactWeight ρ δ L y * h m n L y) volume := by
  exact integrable_selectedContactWeight_mul_h hm hn

#print axioms measurable_selectedContactWeight
#print axioms selectedContactWeight_nonneg
#print axioms selectedContactWeight_le_of_contactValue_bounds
#print axioms integrable_selectedContactWeight_mul_h
#print axioms integrable_selectedContactWeight_mul_h_of_nonneg_bounded_contactValues

end

end VPSP.R4BranchSelectedWeightIntegrability20260924
