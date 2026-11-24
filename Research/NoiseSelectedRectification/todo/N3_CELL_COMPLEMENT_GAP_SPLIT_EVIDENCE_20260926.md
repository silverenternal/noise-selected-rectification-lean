# N3 cell-complement gap split evidence (2026-09-26)

## Claim

`N3CellComplementGapSplit20260926.lean` proves the exact cellwise remainder
adapter

```text
cellᶜ ⊆ gap ∪ (region \ cell)
```

whenever `regionᶜ ⊆ gap`.  Its allocation specialization rewrites the
cross-region remainder for a selected cell as a union of other allocated
cells when `region = ⋃ i, cell i`:

```text
univ \ cell n ⊆ gap ∪ ⋃ m, (cell m \ cell n).
```

This is a genuine set-theoretic bridge for combining the already proved
whole-promoted-region Gaussian-gap estimate with a separately proved
cross-cell tail bound.  It does not identify an individual physical cell
with a chart image, prove Hausdorff/coarea transport, or close the N3 fixed
cell caller.

## Verification

```sh
lake env lean Research/NoiseSelectedRectification/N3CellComplementGapSplit20260926.lean
```

The module reports only the trusted baseline axioms `propext`,
`Classical.choice`, and `Quot.sound`; it uses no `sorryAx` or user axiom.
It is registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.

## Boundary

The cross-cell union remains an explicit analytic/geometric obligation.  The
existing finite countermodels show that whole-region suppression alone cannot
be promoted to one-cell suppression.
