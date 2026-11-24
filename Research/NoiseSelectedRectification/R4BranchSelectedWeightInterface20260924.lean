import Mathlib
import Research.NoiseSelectedRectification.R4BranchSelectedWeightIntegrability20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedNearestContactWeightAtom

/-!
# Exact interface between the two R4 selected-contact weight declarations
-/
namespace VPSP.R4BranchSelectedWeightInterface20260924

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchSelectedWeightIntegrability20260924
open VPSP.R4BranchAdaptedNearestContactWeightAtom

/-- The two independently introduced names have exactly the same literal
branch-selected contact value and the same tie convention. -/
theorem selectedContactWeight_eq_nearestContactWeight
    (ρ : ℝ → ℝ) (δ L y : ℝ) :
    selectedContactWeight ρ δ L y = nearestContactWeight ρ δ L y := rfl

/-- The Hölder-error atom's weight times the literal kernel is integrable. -/
theorem integrable_nearestContactWeight_mul_h {ρ : ℝ → ℝ} {δ L : ℝ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    Integrable (fun y : ℝ => nearestContactWeight ρ δ L y * h m n L y) volume := by
  simpa only [← selectedContactWeight_eq_nearestContactWeight] using
    (integrable_selectedContactWeight_mul_h (ρ := ρ) (δ := δ) (L := L) hm hn)

/-- Positivity at both physical contact values makes the Hölder-error atom's
weight nonnegative pointwise. -/
theorem nearestContactWeight_nonneg {ρ : ℝ → ℝ} {δ L : ℝ}
    (hzero : 0 ≤ ρ 0) (hcontact : 0 ≤ ρ (δ * L)) (y : ℝ) :
    0 ≤ nearestContactWeight ρ δ L y := by
  simpa only [← selectedContactWeight_eq_nearestContactWeight] using
    (selectedContactWeight_nonneg (ρ := ρ) (δ := δ) (L := L) hzero hcontact y)

#print axioms selectedContactWeight_eq_nearestContactWeight
#print axioms integrable_nearestContactWeight_mul_h
#print axioms nearestContactWeight_nonneg

end
end VPSP.R4BranchSelectedWeightInterface20260924
