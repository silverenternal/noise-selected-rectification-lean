# G1-2 affine single-child selector obstruction — blueprint (2026-09-24)

## Question

Can the concrete affine facts already proved for the actual anchored images
and labelled canonical allocated slices produce
`HasAffineSingleCanonicalChildSelector` without a new containment or
refinement theorem?

## Available exact inputs

For every affine anchored index, the joint bridge proves that the actual image
is the union of its intersections with the pairwise-disjoint labelled
canonical children.  The affine label is `Unit`, so its equality or its
dimension (`1`) records only stratum identity.  The desired selector instead
chooses one natural-number *allocation index* whose allocated slice contains
the entire anchored image.

## Atomic falsification

Use the existing `jointCell` algebra with one nonempty `Bool` anchored cell,
the identity slice, and canonical children `{false}` and `{true}`.  Prove
their pairwise disjointness and exact union reassembly, then prove that no
single child has a joint cell equal to the original anchored cell.

## Exit criterion

The result is an interface countermodel only.  It does not refute the
concrete affine allocation.  A future affine producer must prove a literal
whole-image containment in one `affineCanonicalChild`, or construct an
anchored allocation refined along those actual child boundaries.
