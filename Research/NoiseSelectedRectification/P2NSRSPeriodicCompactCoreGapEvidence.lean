import Research.NoiseSelectedRectification.P2NSRSCompactCoreGapComposition
import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative

/-!
# Periodic compact-core/gap evidence

The compact-core composition has a literal geometric restriction: its
remainder is outside `interior R`, while the proposed core/remainder union
must cover all of `C`.  Thus the part of `C` inside `interior R` must already
belong to the core.  A lower-dimensional sheet core therefore cannot cover a
nondegenerate ambient compact neighbourhood.
-/

namespace VPSP.P2NSRSPeriodicCompactCoreGapEvidence

open Set Topology Metric
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P1PeriodicMixedCodimensionWitness

noncomputable section

/-- The two cover premises required by the compact-core/gap composition force
the interior part of the ambient compact set into the core. -/
theorem compactCore_contains_compact_interior
    {X : Type*} [TopologicalSpace X]
    (C K R : Set X) (remainder : ℝ → Set X)
    (hremainder : ∀ epsilon, remainder epsilon ⊆ C \ interior R)
    (hcover : ∀ epsilon, C ⊆ K ∪ remainder epsilon) :
    C ∩ interior R ⊆ K := by
  intro x hx
  rcases hcover 1 hx.1 with hxK | hxrem
  · exact hxK
  · exact False.elim ((hremainder 1 hxrem).2 hx.2)

/-- A literal, but degenerate, periodic compact cover: one sheet point is a
compact same-rank core, and the omitted ambient remainder is empty. -/
def periodicSingletonCompact : Set Plane :=
  {pairToPlane (periodicSheetPoint 0)}

def periodicSingletonGapRegion : Set Plane :=
  ball (pairToPlane (periodicSheetPoint 0)) 1

def periodicSingletonRemainder (_epsilon : ℝ) : Set Plane := ∅

theorem isCompact_periodicSingletonCompact : IsCompact periodicSingletonCompact := by
  exact isCompact_singleton

theorem periodicSingletonCompact_subset_sheet :
    periodicSingletonCompact ⊆ periodicNSRSSkeleton.stratum (Sum.inl ()) := by
  intro x hx
  rcases hx with rfl
  change (planeToPair (pairToPlane (periodicSheetPoint 0))).2 = 0
  rw [planeToPair_pairToPlane]
  simp [periodicSheetPoint]

theorem periodicSingletonCompact_normalRank_one :
    ∀ x ∈ periodicSingletonCompact, periodicNSRSSkeleton.normalRank x = 1 := by
  intro x hx
  rcases hx with rfl
  exact finrank_periodicPlaneForward_fderiv_range_on_sheet 0

theorem periodicSingleton_zeroFibre_subset_interior_gap :
    periodicNSRSSkeleton.zeroFibre ∩ periodicSingletonCompact ⊆
      interior periodicSingletonGapRegion := by
  intro x hx
  rcases hx.2 with rfl
  exact mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds _ (by norm_num))

theorem periodicSingleton_remainder_subset_gap :
    ∀ epsilon, periodicSingletonRemainder epsilon ⊆
      periodicSingletonCompact \ interior periodicSingletonGapRegion := by
  intro epsilon x hx
  exact False.elim hx

theorem periodicSingleton_compact_cover :
    ∀ epsilon, periodicSingletonCompact ⊆
      periodicSingletonCompact ∪ periodicSingletonRemainder epsilon := by
  intro epsilon x hx
  exact Or.inl hx

end

end VPSP.P2NSRSPeriodicCompactCoreGapEvidence

#print axioms VPSP.P2NSRSPeriodicCompactCoreGapEvidence.compactCore_contains_compact_interior
#print axioms VPSP.P2NSRSPeriodicCompactCoreGapEvidence.periodicSingleton_compact_cover
