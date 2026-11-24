# R4 compact-separation envelope integrability evidence

Date: 2026-09-24

Focused verification:

```sh
lake build Research.NoiseSelectedRectification.R4CompactSeparationEnvelopeIntegrability20260924
lake env lean Research/NoiseSelectedRectification/R4CompactSeparationEnvelopeIntegrability20260924.lean
```

Both commands passed on 2026-09-24.  The registered build completed 8,655
jobs and the transitive trusted boundary checked 14,973 VPSP declarations.
The source prints the axiom closure of
`integrable_compactEnvelope`; it contains only `propext`,
`Classical.choice`, and `Quot.sound`.  The module is registered in
`lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean` for the
transitive trusted-boundary audit.

`scripts/check_nsr_trusted_boundary.sh` also passed after registration: its
whole-source scan found no `sorry`, custom axiom, or opaque declaration, and
its registered proof-term audit accepted only the standard Lean foundations.

The evidence concerns only `Integrable E volume`; it is not evidence of a
domination, a normalized ratio, or any downstream compact-separation claim.
