# Periodic explicit Plane atlas bridge (2026-09-27)

Status: `in_progress` for a separate explicit physical atlas; the canonical least reciprocal-grid selector remains unresolved.

## Existing predecessors

The requested explicit route already has most geometry: `P1PeriodicMixedCodimensionPhysicalAllocation.lean` defines one sheet tube, disjoint isolated-root boxes, a measurable countable `PhysicalTubeAllocation (ℝ × ℝ)`, and the low-energy union cover. `P2NSRSPeriodicExplicitNonescape.lean` transports that union to `Plane`, proves the `1/16` squared-residual barrier and a super-polynomial complementary likelihood bound. `P2NSRSPeriodicP1Calibration.lean` proves the exact Euclidean/product residual-energy and volume-preserving transport. `P2NSRSPeriodicGenericPosteriorBridge.lean` already identifies the concrete positive-noise posterior with the generic NSR-S posterior and transfers the bounded-Lipschitz limit.

## New small bridge

1. Pull back each actual P1 sheet/isolated cell along `planeToPair`, forming a `PhysicalTubeAllocation Plane` with the same natural-number labels. Prove each cell measurable and the family pairwise disjoint by inverse-image transport, and identify its cemetery with `periodicNSRSExplicitPhysicalRegionᶜ` exactly.
2. Prove the explicit Plane allocation has uniform nonescape: `‖periodicNSRSSkeleton.residual x‖ < 1/4` places x in its cell union. Use the already checked squared-energy cover and elementary squaring; no chosen strict-IFT source appears.
3. Reuse the exact complement barrier and posterior transport. Report that the resulting explicit atlas can support this **concrete periodic posterior** and its existing P1-derived asymptotics, but cannot be substituted into generic N1/N2 theorems whose set arguments are literally `nearLevelCanonicalAllocatedCell` or whose COV determinant belongs to the canonical rank-selected chart.

## Failure gate

The physical tube boxes are not proved subsets of actual least-grid canonical sources, nor do they carry the full `IsCanonicalOwnedCOVCell` chart contract. In particular, a theorem about their cemetery does not construct `HasCanonicalNearLevelNonescape periodicNSRSSkeleton ...`. Do not rename this allocation as canonical or use it to discharge a canonical-selector hypothesis.

## Checked bridge and posterior boundary

`N2PeriodicExplicitPlaneAtlasBridge20260927.lean` now constructs the transported `PhysicalTubeAllocation Plane`. Its literal cell union is definitionally identified with the already certified `periodicNSRSExplicitPhysicalRegion`; the cemetery equality is exact. For the actual Euclidean NSR-S residual it proves the fixed norm threshold `‖residual x‖ < 1/4` implies membership in a cell, uniformly over all tangent positions and isolated-root indices. It also transfers the existing all-polynomial-order complementary likelihood integral bound to this allocation's own cemetery. The underlying P1 allocation already has measurable, pairwise disjoint cells and an energy barrier; the new result makes those cells explicit in the NSR-S ambient.

The concrete periodic posterior **is already proved** by `P2NSRSPeriodicGenericPosteriorBridge.lean` through exact P1/NSR-S measure calibration and bounded-Lipschitz convergence. This explicit atlas is compatible with its literal F-side likelihood and supplies a same-set cemetery estimate. It is not a replacement input for the generic canonical selected-cell posterior chain: those theorems quantify over `nearLevelCanonicalAllocatedCell` and use the rank-selected canonical COV chart determinant. No equality or subset relation between those cells and this physical atlas is proved. Thus the explicit route supports the concrete periodic posterior independently, while `HasCanonicalNearLevelNonescape` stays open.

Focused replay: `lake env lean Research/NoiseSelectedRectification/N2PeriodicExplicitPlaneAtlasBridge20260927.lean` exits 0. All five printed theorems have only `propext`, `Classical.choice`, and `Quot.sound`.
