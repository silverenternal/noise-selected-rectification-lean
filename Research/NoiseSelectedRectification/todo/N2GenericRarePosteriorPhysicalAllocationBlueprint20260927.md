# Generic rare posterior on a physical allocation (2026-09-27)

For a fixed physical partition write the evidence as `sheet + isolated + cemetery`.
The sheet has leading mass `L ε^q` and a finite first variation at order
`ε^(q+1)`; the isolated numerator has coefficient `A` at order `ε^(q+1)`;
the cemetery is negligible at that order. If the actual posterior event is
identified with `isolated / evidence` for positive `ε`, then its mass divided
by `ε` tends to `A/L`, provided `L > 0`.

The proof must derive the evidence's leading limit from the same physical
partition, rather than inserting a separate evidence asymptotic. It must
also expose an analytic entry point: a dominated fixed-coordinate sheet
variation and a dominated countable sum of isolated physical cells. `A > 0`
is needed only to conclude a strictly positive rare-event rate; `L > 0`
ensures both a nonzero denominator and positivity of the leading evidence.

The periodic explicit Plane atlas is a separate already-certified instance.
This theorem does not identify its isolated union with the opaque canonical
near-level allocation, and does not certify the analytic hypotheses for an
arbitrary forward map.
