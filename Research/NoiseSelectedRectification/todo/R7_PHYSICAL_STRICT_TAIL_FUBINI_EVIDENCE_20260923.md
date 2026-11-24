# R7 physical strict-tail Fubini atom — evidence (2026-09-23)

`R7PhysicalStrictTailFubiniAtom20260923.lean` proves that the literal strict
physical tail `{(x,w) | T n < x^2}` is invariant under the normal-skew
preimage, transports its raw mass exactly to the target joint-density law,
and rewrites it as the actual Tonelli iterated `lintegral` with the strict
indicator retained. It also rewrites the integrand through the square density.

Focused Lean compilation and registered-tree replay pass without `sorry` or
nonstandard axioms. This establishes the physical Fubini layer only. The
inner target-fibre integral has not yet been evaluated as the equation-(49)
soft cutoff, and the two-branch square COV has not yet been applied to the
unbounded strict tail.
