# N1: nonvacuous area-squeeze neighborhoods and measurable restrictions

## Missing interface

`exists_compact_borel_inverseTangentSlice_areaSqueeze_cell` returns an
existential compact Borel set. Its statement does not assert that the cell
contains a neighborhood of the tangent base (even nonemptiness is not
exported). Its proof constructs useful cells, but a downstream cover cannot
recover this property from the statement. An arbitrary compact set with all
the displayed pointwise bounds could be empty.

## New node

For the same literal NSR-S data, clean compatibility, ownership, stratum point,
coordinate equivalence and `0 < delta < 1`, construct `r > 0` such that the
closed tangent ball at the existing IFT base:

1. is compact, Borel and a neighborhood of that base;
2. is owned by the literal stratum and has continuous, positive Jacobian in
   the `delta` window;
3. admits injectivity and both project-normalized Hausdorff mass inequalities
   on **every subset** of that ball;
4. admits the Jacobian measurability and integral squeeze on every **Borel**
   subset of that ball, so later disjoint refinements use the same bounds.

Choose the minimum of the positive strict-derivative remainder radius and
the positive owned continuous-Jacobian radius. Derive the two secants from
the strict remainder and isometric base derivative. Derive injectivity from
the positive lower secant. Apply the existing restricted-inverse Hausdorff
bound and the existing Jacobian integral estimate to each subcell.

## Boundary and validation

This closes a neighborhood/subdivision prerequisite of the area proof, not
the area equality. Sending `delta` to zero on different shrinking balls is
not an equality proof on a fixed cell: a compatible covering and countable
assembly, with the live tangent Jacobian, are still required.

No atlas, radius, or remainder is added as a primitive F-side assumption.
No extra axiom or external area theorem may enter the Lean proof. A focused
Lean check and declaration-level `#print axioms` must precede promotion of
this node. Omitting `r > 0` would reintroduce the coverage gap.
