# R4 branch-adapted left-halfline transport evidence

Date: 2026-09-24

Focused replays:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedLeftHalflineTransportAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedLeftHalflineTransportAtom20260924
```

Both pass.  The printed axiom closure of every declaration is limited to
`propext`, `Classical.choice`, and `Quot.sound`; in particular it contains no
`sorryAx`.

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  This evidence records only the exact
left-halfline substitution and power-scale identity.  It does not claim the
contact-moment scaling inequality, profile integrability, a normalizer lower
bound, display (13), or display (14).
