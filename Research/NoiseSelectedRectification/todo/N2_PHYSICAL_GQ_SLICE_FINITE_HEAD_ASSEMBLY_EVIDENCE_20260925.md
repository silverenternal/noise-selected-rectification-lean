# N2 finite-head labelled slice assembly (2026-09-25)

`N2PhysicalGqSliceFiniteHeadAssembly20260925.lean` proves the finite-head
bookkeeping needed after the labelled physical zero-slice bridge: if each
slice mass is bounded by the mass of its owner label and the label map is
injective on the selected finite head, then the slice sum is bounded by the
sum over the image owner masses.

The injectivity premise is intentional. Without it, repeated owner labels
would charge one stratum budget multiple times. The theorem is therefore a
finite-head aggregation middleware, not a global allocation theorem.
