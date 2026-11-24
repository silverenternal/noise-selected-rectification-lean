# G0 Lean build strategy evidence — 2026-09-12

The Lake project is `/home/hugo/codes/noise-selected-rectification-lean`.
Its default target is the `FlowAArchitectureProofs` library, whose roots
explicitly enumerate research modules.

## Initial registration gap

Before the local Gram and compact-cell modules were registered, the attempted
`lake build Research.NoiseSelectedRectification.P2G2LocalNormalGramCertificate`
was rejected. Focused `lake env lean path/to/File.lean -o /tmp/File.olean`
checks worked after their imported project dependencies had been built.
That was an initial-state limitation, not a current pending build.

## Current integrated route

The four added Gram/compact/tangent/owned-cell modules and the two new
`P2NSRSAreaSqueezeNeighborhood`/`P2BareCellEnvelope` modules are now explicit
roots in `lakefile.lean` and imports in `scripts/NSRTrustedBoundary.lean`.
Thus the normal library build and transitive trusted-boundary audit include
all six, rather than relying solely on temporary output files.

The final `lake build` exited 0 (`9135 jobs`), followed by
`lake env lean scripts/NSRTrustedBoundary.lean`, also exit 0 (`9776 VPSP
declarations`). Exact records are in `G0_reproducibility_log.md`.
