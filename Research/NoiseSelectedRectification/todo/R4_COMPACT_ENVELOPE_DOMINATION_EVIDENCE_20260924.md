# R4 compact envelope domination evidence

Date: 2026-09-24

Focused verification:

```sh
lake env lean Research/NoiseSelectedRectification/R4CompactEnvelopeDomination20260924.lean
lake build Research.NoiseSelectedRectification.R4CompactEnvelopeDomination20260924
bash scripts/check_nsr_trusted_boundary.sh
```

The focused Lean check and registered build passed on 2026-09-24.  The build
completed 8,659 jobs.  Both exported declarations print only `propext`,
`Classical.choice`, and `Quot.sound` in their axiom closures.  The module is
registered in `lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.

The full trusted-boundary script passed on 2026-09-24: its source scan found
no `sorry`, custom axiom, or opaque declaration, and its registered proof-term
audit accepted only the standard Lean foundations.
