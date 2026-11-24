# N3 evidence-floor composition evidence (2026-09-13)

The composition blueprint is implemented by
`VPSP.P2NSRSPromotedComplementTail.eventually_residualEvidence_ge_selectedCell_floor_of_rescaled_limit`.
It takes a positive limit `L` of the literal allocated-cell integral divided
by `epsilon ^ q` and derives the eventual lower bound
`(L / 2) * epsilon ^ q ≤ energyGapEvidence ... epsilon`.

Focused command (from the Lake root):

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSPromotedComplementTail.lean
```

The command passed on 2026-09-13.  Its `#print axioms` output for the target
declaration is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

No `sorryAx` or project-specific axiom occurs.  Source hash at verification:
`a61e214865ae48e5f9e74bfc62387869710d45ba11e42dab0d9545e3fb37c584`.

This is a genuine composition step.  It does not establish the upstream
positive rescaled cell limit, inverse-chart area transport, or global `G_q`
domination, so N3 and the parent gates remain open.
