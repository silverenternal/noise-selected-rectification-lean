# Certified physical envelope finite head (2026-09-25)

`N2CertifiedPhysicalEnvelopeHead20260925.lean` proves the strongest compact
physical-head statement available from the current certified allocation:

* under an explicit `ContinuousOn` witness for each actual slice map on its
  retained closed tangent ball, the finite union of full closed-ball slice
  images is compact;
* the finite union of actual allocated slice images is contained in that
  compact envelope, by the certified `tangent_subset` field.

The module builds successfully with `lake build` and all declarations use only
`propext`, `Classical.choice`, and `Quot.sound`.

This does not claim compactness of the allocated image itself.  The allocation
API gives only a measurable tangent cell; a measurable subset of a compact
ball need not be compact.  Thus the exact remaining input for a true compact
allocated head is closedness/compactness of each tangent cell (or an exact
finite rectangle decomposition with remainder control).  The envelope bridge
is conditional on continuity, and its containment is literal for the same
allocation.
