# R4 compact pointwise domination evidence

Date: 2026-09-24

Verification after registration:

```sh
lake env lean Research/NoiseSelectedRectification/R4CompactPointwiseDomination20260924.lean
lake build Research.NoiseSelectedRectification.R4CompactPointwiseDomination20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

All commands passed on 2026-09-24.  The target build completed 8,657 jobs and
the registered trusted-import traversal checked 14,965 `VPSP` declarations.
The source prints the axiom closure of all three exported statements; each
contains only `propext`, `Classical.choice`, and `Quot.sound`.  The full
trusted-boundary script also passed with no `sorry`, custom axiom, or opaque
source in the research tree.
