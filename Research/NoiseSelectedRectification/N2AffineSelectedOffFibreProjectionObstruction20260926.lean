import Mathlib

/-!
An elementary two-disc model of the overlap created by sequential
disjointification. Both source discs have centres on the same zero fibre and
the same radius. The later allocated cell can have an off-fibre point whose
tangent coordinate is absent from its selected zero section. This is a
counterexample to deriving the required whole-cell base containment solely
from zero-section geometry; it is not a claim about the noncomputably chosen
order of the project's actual affine allocation.
-/

namespace VPSP.N2AffineSelectedOffFibreProjectionObstruction20260926

private def firstDisc : Set (ℝ × ℝ) :=
  {p | (p.1 + (1 / 2 : ℝ)) ^ 2 + p.2 ^ 2 < 1}

private def secondDisc : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 < 1}

private def laterAllocatedCell : Set (ℝ × ℝ) :=
  secondDisc \ firstDisc

private def laterZeroSection : Set ℝ :=
  {s | (s, (0 : ℝ)) ∈ laterAllocatedCell}

/-- The second unit disc has an off-fibre point above tangent coordinate zero,
but disjointification removes the zero-fibre point at that coordinate. -/
theorem offFibre_projection_not_in_same_selectedZeroSection :
    (0 : ℝ) ∈ Prod.fst '' laterAllocatedCell ∧
      (0 : ℝ) ∉ laterZeroSection := by
  constructor
  · refine ⟨(0, (9 / 10 : ℝ)), ?_, rfl⟩
    unfold laterAllocatedCell secondDisc firstDisc
    constructor <;> norm_num
  · unfold laterZeroSection laterAllocatedCell secondDisc firstDisc
    norm_num

/-- Consequently the later full-cell tangent projection is not contained in
its selected zero section, even for two equal-radius discs with zero-fibre
centres. -/
theorem no_same_selectedZeroSection_base_containment :
    ¬ Prod.fst '' laterAllocatedCell ⊆ laterZeroSection := by
  intro h
  exact offFibre_projection_not_in_same_selectedZeroSection.2
    (h offFibre_projection_not_in_same_selectedZeroSection.1)

end VPSP.N2AffineSelectedOffFibreProjectionObstruction20260926

#print axioms VPSP.N2AffineSelectedOffFibreProjectionObstruction20260926.no_same_selectedZeroSection_base_containment
