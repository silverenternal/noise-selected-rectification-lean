# Affine single-child selector criterion blueprint (2026-09-24)

## Target

Audit the exact condition under which the existing affine anchored/canonical
cross-indexed refinement can collapse to the older
`AnchoredCanonicalSliceBridge` interface.

## Same-type middleware

For the existing affine allocation `A`, retain the tangent type attached to
one anchored index `i`.  The selected cross-cell is

```text
A.anchored.tangentCell i ∩ actualZeroSlice(center i)⁻¹'(canonical (selector i)).
```

Prove that this cross-cell equals the original tangent cell for every `i` if
and only if the already named single-child selector holds.  This is a
sufficient construction of the old bridge because both sides use the same
actual slice and same canonical child family.

## Falsification gate

The established union reassembly is not a sufficient premise: it permits a
single anchored cell to meet several pairwise-disjoint canonical children.
No theorem may choose `selector i` merely from union coverage.  If exact
cross-cell equality is not supplied or derived from a new refinement, record
the bridge as open and preserve the cross-indexed consumer.
