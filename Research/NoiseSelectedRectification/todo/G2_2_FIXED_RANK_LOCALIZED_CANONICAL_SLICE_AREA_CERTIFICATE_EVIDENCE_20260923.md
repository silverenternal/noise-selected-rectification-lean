# Fixed-rank localized canonical-slice area certificate — evidence (2026-09-23)

`G2_2FixedRankLocalizedCanonicalSliceAreaCertificate20260923.lean` is registered
in both `lakefile.lean` target lists and imported by `scripts/NSRTrustedBoundary.lean`.

Its checked theorem
`exists_fixedRankLocalized_commonCanonicalZeroSlice_area_certificate` takes a
literal zero-fibre stratum anchor, a measurable local cell, and one canonical
allocation label.  It obtains a positive ambient-ball radius and an ambient-open
`V`, then defines the displayed set literally as

```text
(cell ∩ canonicalAllocatedCell k ∩ zeroFibre) ∩ V ∩ {normalRank = normalRank x}.
```

The theorem proves that set is Borel, lies in the certified ambient ball and
literal zero fibre, lies in the labelled canonical stratum slice, is the image
of a measurable `actualZeroSlice` tangent cell, and has the exact intrinsic
Hausdorff/normal-Gram integral identity.  The ambient-ball containment is an
explicit prerequisite for reusing the local formula; it is not inferred from
canonical allocation.

Focused verification passed:

```sh
lake build Research.NoiseSelectedRectification.G2_2FixedRankLocalizedCanonicalSliceAreaCertificate20260923
```

The target replay built 8,834 jobs and its axiom report for the new theorem
contains only `propext`, `Classical.choice`, and `Quot.sound`.

The subsequent boundary-import command was attempted, but is currently blocked
by an independently registered, unbuilt module:
`R7BranchAwareFixedNormalModel20260923.olean` is absent.  This is a repository
build-order state, not a failure of this area-certificate module; no global
replay or boundary count is claimed here.

This result does **not** establish nonemptiness, positive Hausdorff mass,
area preservation under an arbitrary shrink, charge positivity, product/COV
transport, or a G2-2/NSR-S conclusion.
