import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# N2 source/physical absolute-continuity gate

The source-to-physical obstruction is sharpened here into the exact measure
condition needed by any null-set transport route.  A universal implication
from source-null sets to physical-null sets is precisely absolute continuity
of the physical measure with respect to the source measure.  This is a
necessary interface, not a physical Hausdorff/COV theorem.
-/
namespace VPSP.N2SourcePhysicalAbsoluteContinuityNecessary20260926

open Set MeasureTheory

/-- Exact logical form of the null-set transport gate.

`ν ≪ μ` is not an optional analytic decoration: it is equivalent to the
universal source-null-to-physical-null implication.  Any N2 route that moves
an intrinsic source charge to a physical measure must therefore provide this
relation (or a stronger cellwise substitute) before using nullity.
-/
theorem source_null_transfer_iff_physical_absolutelyContinuous
    (μ ν : Measure ℝ) :
    (∀ s : Set ℝ, μ s = 0 → ν s = 0) ↔ ν ≪ μ := by
  constructor
  · intro h s hs
    exact h s hs
  · intro h s hs
    exact h hs

/-- Failure of absolute continuity supplies a concrete source-null set with
positive physical mass; this is the contrapositive gate used by obstruction
audits. -/
theorem not_physical_absolutelyContinuous_iff_exists_source_null_positive
    (μ ν : Measure ℝ) :
    ¬ ν ≪ μ ↔ ∃ s : Set ℝ, μ s = 0 ∧ ν s ≠ 0 := by
  constructor
  · intro h
    by_contra hall
    apply h
    intro s hs
    by_contra hν
    exact hall ⟨s, hs, hν⟩
  · rintro ⟨s, hs, hν⟩ h
    exact hν (h hs)

end VPSP.N2SourcePhysicalAbsoluteContinuityNecessary20260926

#print axioms VPSP.N2SourcePhysicalAbsoluteContinuityNecessary20260926.source_null_transfer_iff_physical_absolutelyContinuous
#print axioms VPSP.N2SourcePhysicalAbsoluteContinuityNecessary20260926.not_physical_absolutelyContinuous_iff_exists_source_null_positive
