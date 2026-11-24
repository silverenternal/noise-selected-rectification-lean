# Uniform finite tail plus compact physical envelope (2026-09-25)

`N2UniformTailCompactEnvelope20260925.lean` combines the existing uniform
finite-head pure-dimensional tail with the same returned certified allocation's
conditional compact physical envelope.  Under an explicit universal
`ContinuousOn` premise for each certified slice on its retained closed tangent
ball, it returns one allocation, owner, geometry, exact principal cells, and a
finite head such that:

* the certified finite-noise tail at epsilon `1` is below any prescribed
  `eta` (the underlying head remains uniform for all positive epsilon);
* the finite full-ball physical envelope head is compact;
* the actual finite allocated slice-image head is contained in that envelope.

The module builds with `lake build` and uses only standard kernel axioms.
The result does not assert compactness of the allocated image itself: the
current allocation stores only measurable tangent cells.  Closedness or
compactness of those cells, or an exact same-allocation rectangle decomposition,
remains necessary for replacing the envelope inclusion by equality/compactness.
