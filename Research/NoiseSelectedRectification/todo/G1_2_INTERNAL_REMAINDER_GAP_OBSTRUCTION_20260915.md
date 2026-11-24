# G1-2 internal-remainder gap obstruction

Date: 2026-09-15

Status: **passed as a narrow Lean countermodel; the generic internal-gap and
a.e.-null route is retired.** G1-2 and G2-2 remain `in_progress`.

## Candidate tested

The candidate tried to derive, from a generic open source cover, least-index
allocation, zero-fibre trace, and near-level membership, one of:

```text
an internal allocated remainder is Lebesgue-a.e. null;
an internal allocated remainder has a uniform positive residual gap.
```

Either conclusion would have made the existing tail or a.e.-replacement
interfaces applicable.  Neither follows from those current generic facts.

## Kernel-checked model

`P2InternalRemainderGapObstruction.lean` uses the smooth residual
`gapOnlyForward` from the existing near-level-gap counterexample.  Its first
source is the fixed half-normal strip `U0`; its second source is the whole
ambient product.  The least-index second cell is `D1 = U1 \\ U0`.

Lean proves all of the following:

```text
D1 intersect zeroFibre = empty;
volume(D1) > 0;
every supplied escaping low-energy sequence point lies in D1;
there is no delta > 0 uniformly bounded below by |gapOnlyForward| on D1.
```

Thus `D1` is neither Lebesgue-a.e. null nor internally separated from low
residual values, despite being an allocated cell with empty own trace.  This
is exactly the failure that a generic G1-2 internal-remainder theorem would
need to exclude.

## Scope

This does not refute every internal-gap construction.  In particular, a
fixed bounded-window model can leave a remainder with a positive gap.  It
refutes only automatic derivation from the listed generic allocation data.
An admissible reopening must obtain its gap, nullity, or
section-controlled redistribution from additional NSR-S geometry and must
fail to instantiate this model.

## Verification

```sh
lake env lean Research/NoiseSelectedRectification/P2InternalRemainderGapObstruction.lean
lake build Research.NoiseSelectedRectification.P2InternalRemainderGapObstruction
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused replay prints only `propext`, `Classical.choice`, and
`Quot.sound` for the four declarations.  Source SHA-256:

```text
b857b6db61830e2a4e6d04c11a13fc34e7202315616c1da27872e4e720f1b122
```
