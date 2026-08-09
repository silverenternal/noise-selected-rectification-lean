import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Research.NoiseSelectedRectification.P2ResidualNonescape

/-!
# Strict physical tube incidence

The first P2 theorem class does not repair overlapping charts by a priority
rule.  Instead it requires literal usable normal-tube images to be pairwise
disjoint.  This module records exactly the resulting physical allocation,
without a posterior, an atlas budget, or a countable coefficient series.
-/

namespace VPSP.P2StrictPhysicalIncidence

open MeasureTheory Set
open VPSP.P2ResidualNonescape

noncomputable section

/-- A countable family of *physical* tube images with strict incidence.  The
members may later be derived from normal offset maps of distinct fibre strata;
the structure itself does not encode a chart parametrisation or a selection
priority. -/
structure StrictPhysicalTubeAllocation (X ι : Type*) [Countable ι]
    [MeasurableSpace X] where
  tube : ι → Set X
  tube_measurable : ∀ i, MeasurableSet (tube i)
  pairwise_disjoint : ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (tube i) (tube j)

namespace StrictPhysicalTubeAllocation

variable {X ι : Type*} [Countable ι] [MeasurableSpace X]
variable {Y : Type*} [NormedAddCommGroup Y]

/-- The literal allocated region; no least-index reduction is applied. -/
def allocated (data : StrictPhysicalTubeAllocation X ι) : Set X :=
  ⋃ i, data.tube i

/-- The literal cemetery left by the physical allocation. -/
def cemetery (data : StrictPhysicalTubeAllocation X ι) : Set X :=
  data.allocatedᶜ

theorem measurableSet_allocated (data : StrictPhysicalTubeAllocation X ι) :
    MeasurableSet data.allocated := by
  unfold allocated
  exact MeasurableSet.iUnion data.tube_measurable

theorem measurableSet_cemetery (data : StrictPhysicalTubeAllocation X ι) :
    MeasurableSet data.cemetery :=
  (measurableSet_allocated data).compl

theorem tube_subset_allocated (data : StrictPhysicalTubeAllocation X ι) (i : ι) :
    data.tube i ⊆ data.allocated := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨i, hx⟩

theorem disjoint_tubes (data : StrictPhysicalTubeAllocation X ι) {i j : ι}
    (hij : i ≠ j) : Disjoint (data.tube i) (data.tube j) :=
  data.pairwise_disjoint hij

/-- A point has at most one physical tube label.  This is the exact place
where the strict first P2 class avoids an artificial overlap allocation. -/
theorem eq_of_mem_two_tubes (data : StrictPhysicalTubeAllocation X ι)
    {i j : ι} {x : X} (hxi : x ∈ data.tube i) (hxj : x ∈ data.tube j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.1 (disjoint_tubes data hij) hxi hxj

theorem allocated_union_cemetery (data : StrictPhysicalTubeAllocation X ι) :
    data.allocated ∪ data.cemetery = Set.univ := by
  ext x
  simp [cemetery]

theorem allocated_disjoint_cemetery (data : StrictPhysicalTubeAllocation X ι) :
    Disjoint data.allocated data.cemetery := by
  exact disjoint_compl_right

/-- Attach the F-side nonescape condition to the same literal allocation. -/
def withResidualNonescape (data : StrictPhysicalTubeAllocation X ι)
    (forward : X → Y) (target : Y) (level : ℝ) (hlevel : 0 < level)
    (hcaptured : ∀ x : X, ‖forward x - target‖ < level → x ∈ data.allocated) :
    ResidualNonescapeData X Y :=
  { forward := forward
    target := target
    allocated := data.allocated
    level := level
    level_pos := hlevel
    near_level_captured := hcaptured }

/-- The cemetery of a strict physical allocation inherits the exact residual
barrier, with no posterior-tail premise. -/
theorem residual_sq_lower_bound_on_cemetery (data : StrictPhysicalTubeAllocation X ι)
    (forward : X → Y) (target : Y) (level : ℝ) (hlevel : 0 < level)
    (hcaptured : ∀ x : X, ‖forward x - target‖ < level → x ∈ data.allocated)
    {x : X} (hx : x ∈ data.cemetery) :
    level ^ 2 ≤ ‖forward x - target‖ ^ 2 := by
  apply residual_sq_lower_bound_outside
    (data.withResidualNonescape forward target level hlevel hcaptured)
  exact hx

end StrictPhysicalTubeAllocation

end

end VPSP.P2StrictPhysicalIncidence

#print axioms VPSP.P2StrictPhysicalIncidence.StrictPhysicalTubeAllocation.eq_of_mem_two_tubes
#print axioms VPSP.P2StrictPhysicalIncidence.StrictPhysicalTubeAllocation.residual_sq_lower_bound_on_cemetery
