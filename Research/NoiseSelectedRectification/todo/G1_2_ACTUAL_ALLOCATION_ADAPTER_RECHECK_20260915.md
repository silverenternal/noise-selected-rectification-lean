# G1-2 actual-allocation adapter recheck

Date: 2026-09-15

Status: **rechecked; no derived section-controlled redistribution.** The
existing adapter, budget, and Gaussian-conversion nodes are valid local Lean
facts, but none removes the open G1-2/G2-2 geometric hypothesis.

## Interfaces inspected

P2NSRSActualTubeAllocation.promotedPhysicalTubeAllocation is definitionally
the already-disjointified nearLevelCanonicalAllocatedCell family. Its cells
are independent of epsilon and its cemetery is the complement of the same
allocated region. Therefore it does not construct a new chartwise product
refinement or restore the literal zero trace lost by least-index allocation.

P2NSRSAllocationBudgetBridge.allocatedCell_integral_le_rescaled_intrinsic_budget
requires the explicit premise hcell_localized: every allocated cell must
already lie in smallRadiusSet rho c epsilon. The current NSR-S allocation
does not derive that premise. The theorem also requires the supplied a.e.
comparison g0 <= rho^q * gq; it cannot turn physical allocation into a
one-time literal slice charge.

The defining small-radius set is the arbitrary sublevel set

    {x | rho x <= c * epsilon}.

Neither rho, c, nor epsilon occurs in the promoted allocation data or its
source-containment theorem. Thus an allocation-to-sublevel conclusion cannot
be obtained by specializing an existing NSR-S theorem: it requires a new
geometric relation between the chosen radius and the physical cells.

P2NSRSActualAllocationGaussianBridge transfers integrals on the same
promoted cells from a compatible Gaussian prior to weighted volume. Its
definitional guard proves that it has not introduced a different cover.
It provides no normal-section containment, normal saturation, or
physical/Hausdorff bridge.

## Fresh focused replay

From the repository root, the following all exited zero:

    lake env lean Research/NoiseSelectedRectification/P2NSRSActualTubeAllocation.lean
    lake env lean Research/NoiseSelectedRectification/P2NSRSAllocationBudgetBridge.lean
    lake env lean Research/NoiseSelectedRectification/P2NSRSActualAllocationGaussianBridge.lean

Every printed declaration used only propext, Classical.choice, and
Quot.sound. This verifies the existing interface boundary. It does not
prove the missing section-controlled redistribution, localize the allocated
cells, close G1-2/G2-2, or promote a later gate.

## Disposition

The actual-allocation adapter and conditional-budget route are **retired as
immediate completion paths**. They are retained as usable downstream
interfaces only after a separately derived
physical redistribution supplies section control, exact or a.e.-controlled
reassembly, and the one-time literal charge split. G1-2 and G2-2 remain
in progress.
