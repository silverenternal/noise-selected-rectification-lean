# N1 certified mass to N2 promoted allocation: verified interface

The F-side definitions support an exact common refinement on the zero fibre and an exact incidence partition in N1's rescaled normal coordinates. They do not yet support a childwise bound for the physical finite-noise posterior mass. Both new Lean files compile individually with `lake env lean` and their `#print axioms` outputs contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Exact-fibre charge transfer

`N1N2CertifiedPromotedChargeTransfer20260926.lean` defines `commonBaseCell i k` as the intersection of N1's certified ambient cell restricted to `data.zeroFibre` with the **original** N2 `nearLevelCanonicalAllocatedCell k`.

* `commonBaseCell_subset_promotedSlice`: `hclean`, `howner`, the canonical near-level nonescape certificate, and nonempty zero fibre suffice. A common zero-fibre point belongs to the canonical source's declared stratum by its existing recognition theorem. No N1 ownership or measure hypothesis is used.
* `commonBaseCell_owner_eq`: additionally uses N1's `HasExactOwnedPrincipalCells` to place the point in `owner i`; the skeleton's disjoint strata force `owner i = nearLevelCanonicalAllocationLabel k` whenever the common base cell is nonempty. This is a theorem about intersecting cells, not an equality of the two index sequences.
* `commonBaseCell_gqCharge_le_sliceCharge`: the cross-cell lies in N2's labelled slice. Both `intrinsicGqMeasure` and `intrinsicMeasure` are definitionally the same sum of the same literal stratum measures, so measure monotonicity gives its charge at most N2 `sliceCharge k`.
* `commonBaseCell_iUnion_eq` and `allocatedGqCharge_eq_tsum_commonBaseCell`: the derived N2 promoted region covers `data.zeroFibre`; its cells are Borel and pairwise disjoint. Hence every N1 cell's intrinsic `G_q` charge is **exactly** the sum of its cross-cell charges.
* `certifiedFiniteNoiseMass_le_commonBaseCharge`: with `GaussianPriorCompatibility`, N1 exact owned principal cells, strengthened inverse rectangle geometry, and `epsilon > 0`, the existing N1 estimate bounds the whole N1 scalar mass by its **N1 centre factor** times the cross-cell `G_q` sum. It does not place the N1 finite-noise integrand into one N2 child.

## Ambient normal-coordinate incidence and precise gap

`N1N2CertifiedNormalTubeIncidence20260926.lean` uses the same Euclidean local inverse and `normalAffine` as `finiteNoiseCellMass`. Its `rawTubeDomain i epsilon` is the rescaled normal rectangle with the certified tangent cell. Because that tangent cell is already inside the certified closed tangent ball, this is the active domain of the N1 normal integrand after tangent restriction. `rawTubeChild i k epsilon` is its preimage of the **actual** N2 promoted cell `k`; `rawTubeCemetery` is its preimage of the complement of the actual promoted region.

`pairwiseDisjoint_rawTubeChild`, `iUnion_rawTubeChild_eq_covered`, and `rawTubeDomain_eq_children_union_cemetery` prove an exact disjoint partition. The theorem `rawTube_children_cover_iff_physical_incidence` identifies the necessary and sufficient **set-level** condition for omitting the cemetery: every active raw coordinate must map into the N2 promoted region. This condition is not a field or assumption of either allocation, and the theorem does not assert it.

The N1 radius is selected independently of N2's near-level cover. Normal rescaling leaves the physical normal coordinate in a fixed radius rectangle, even as `epsilon → 0`: active `u` can extend to order `r / epsilon`. Thus zero-fibre coverage gives no full-rectangle coverage. The existing `N2ZeroFibreTraceCannotIdentifyPhysicalCells20260926.lean` supplies a concrete open-cover counterexample: identical zero-fibre traces and identical full source unions can assign an off-fibre point to different disjointified physical cells. This excludes identifying child labels or transporting finite-noise mass from exact-fibre incidence alone.

For a posterior estimate one must next prove a common measurable COV domain for the N1 inverse chart and the N2 child preimages, control the cemetery contribution (or establish the typed incidence condition above), and match the live Jacobian/Gaussian likelihood to the N1 rescaled integrand. The existing `P2N3LiteralCellLocalCOVComparison20260926.lean` bounds only the portion of a promoted cell inside a supplied inverse image; it supplies neither the needed coverage nor an equality with N1's rescaled cell mass.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/N1N2CertifiedPromotedChargeTransfer20260926.lean
lake env lean Research/NoiseSelectedRectification/N1N2CertifiedNormalTubeIncidence20260926.lean
```

Both commands exited 0. No full build or shared registry/ledger edit was made.
