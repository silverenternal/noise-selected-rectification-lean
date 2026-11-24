# G2 compact constant-rank core mass

Date: 2026-09-15

Status: **kernel-checked local mass theorem; G2-2 remains in progress.**

`P2ActualCompactStratumCoreMass.lean` proves
`exists_finset_actualPhysicalChargeRectangles_eventually_core_mass_le_sum`.
For a compact `K` inside one literal stratum, with constant normal rank `q`
on `K`, it constructs finitely many actual F-derived physical rectangles and
strictly positive literal zero-slice charges.  Assuming integrability of the
actual likelihood at each positive noise, eventually as `epsilon -> 0+`,

```text
integral_K likelihood / epsilon^q
  <= sum over the finite rectangles of
       (2*pi)^(q/2) * 2 * literal slice charge.
```

The proof obtains local geometry and charge estimates at each core point,
uses the open interiors for finite compactness, takes the finite eventual
conjunction, and applies the checked finite-union aggregation theorem.

Overlapping rectangles retain repeated right-hand charges.  Therefore this
does not allocate an ambient head, establish a same-piece coarea identity,
or give a countable tail budget.  It is a compact-core predecessor for G2-2,
not a parent-gate completion.

Reproduction from the Lake root:

```sh
lake build Research.NoiseSelectedRectification.P2ActualCompactStratumCoreMass
lake env lean scripts/NSRTrustedBoundary.lean
```

The declaration's transitive axiom report contains only `propext`,
`Classical.choice`, and `Quot.sound`.
