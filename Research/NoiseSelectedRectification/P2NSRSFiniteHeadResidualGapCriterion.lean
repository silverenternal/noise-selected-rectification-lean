import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# Exact residual-gap criterion for finite-head rectangle exhaustion

A family of finite rectangles can cover the residual-near portion of an
ambient source head only when every omitted head point has the corresponding
residual lower bound.  This file records that set-theoretic equivalence with
the strictness at the level-set boundary made explicit.

It supplies no residual gap for any NSR-S head or rectangle family.
-/

namespace VPSP.P2NSRSFiniteHeadResidualGapCriterion

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation

noncomputable section

/-- For the open residual-near set `‖residual z‖ < level`, exhaustion of the
part of `H` below that level by `R` is equivalent to the non-strict residual
lower bound on the omitted part `H \ R`. -/
theorem inter_residualNearLevelSet_subset_iff_omitted_residual_lowerBound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (H R : Set (NSRSAmbient d)) (level : ℝ) :
    H ∩ residualNearLevelSet data level ⊆ R ↔
      ∀ z, z ∈ H \ R → level ≤ ‖data.residual z‖ := by
  constructor
  · intro h z hz
    by_contra hbound
    have hnear : z ∈ residualNearLevelSet data level := by
      change ‖data.residual z‖ < level
      exact lt_of_not_ge hbound
    exact hz.2 (h ⟨hz.1, hnear⟩)
  · intro h z hz
    by_contra hzR
    exact (not_lt_of_ge (h z ⟨hz.1, hzR⟩)) hz.2

/-- The boundary convention changes for a closed residual sublevel set:
covering `‖residual z‖ ≤ level` is equivalent to a *strict* omitted-set
lower bound.  This is separate from the open-near-level criterion above. -/
theorem inter_residualClosedLevelSet_subset_iff_omitted_residual_strictLowerBound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (H R : Set (NSRSAmbient d)) (level : ℝ) :
    H ∩ {z | ‖data.residual z‖ ≤ level} ⊆ R ↔
      ∀ z, z ∈ H \ R → level < ‖data.residual z‖ := by
  constructor
  · intro h z hz
    by_contra hbound
    have hclosed : z ∈ {z | ‖data.residual z‖ ≤ level} := by
      change ‖data.residual z‖ ≤ level
      exact le_of_not_gt hbound
    exact hz.2 (h ⟨hz.1, hclosed⟩)
  · intro h z hz
    by_contra hzR
    exact (not_lt_of_ge hz.2) (h z ⟨hz.1, hzR⟩)

end
end VPSP.P2NSRSFiniteHeadResidualGapCriterion

#print axioms VPSP.P2NSRSFiniteHeadResidualGapCriterion.inter_residualNearLevelSet_subset_iff_omitted_residual_lowerBound
#print axioms VPSP.P2NSRSFiniteHeadResidualGapCriterion.inter_residualClosedLevelSet_subset_iff_omitted_residual_strictLowerBound
