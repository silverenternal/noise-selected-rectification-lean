# R4 coalescing-contact Lean atoms

Status: **checked exact algebraic atoms only**.

This record links a small Lean module to the scalar calculation in
`R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md`. The module is registered in
the Lake roots and project trusted-boundary audit so that the cited algebraic
facts have a reproducible dependency check. It does not promote any analytic
asymptotic, total-variation, priority, or paper-readiness assertion.

## Checked module and statements

`R4CoalescingContactLeanAtoms.lean` uses `Mathlib` and defines

```text
criticalScale(epsilon, p) = epsilon^(1/p).
```

For nonnegative `epsilon` and nonzero natural `p`, Lean checks

```text
criticalScale(epsilon, p)^p = epsilon.
```

This is the exact relation `delta^p = epsilon` used when `p=m+n`; it is not
an asymptotic statement.

For positive `epsilon`, positive `lambda`, and nonzero natural `m,n`, Lean
also checks the two exact substitutions

```text
delta lambda^(-n/m) = epsilon^(1/m) (delta lambda)^(-n/m),
delta lambda^(-m/n) = epsilon^(1/n) (delta lambda)^(-m/n),
```

where `delta = criticalScale(epsilon,m+n)` and the factors in parentheses are
the physical separation `tau = delta lambda`.  These are precisely the
algebraic width identities

```text
a = delta lambda^(-n/m) = epsilon^(1/m) tau^(-n/m),
b = delta lambda^(-m/n) = epsilon^(1/n) tau^(-m/n).
```

The project specialization `(m,n)=(2,4)` is separately checked:

```text
delta = epsilon^(1/6),
delta lambda^(-2) = epsilon^(1/2) tau^(-2),
delta lambda^(-1/2) = epsilon^(1/4) tau^(-1/2).
```

The final two formulas use the formal `tau` expression rather than declaring
a new symbol, so their right-hand parenthesized factor is literally
`criticalScale epsilon 6 * lambda`.

## Reproducibility and trust boundary

Run from the repository root:

```bash
lake env lean Research/NoiseSelectedRectification/R4CoalescingContactLeanAtoms.lean
```

The module ends with `#print axioms` for all six public checked theorems.  On
2026-09-14 each reports only the accepted Lean logical boundary:

```text
'propext', 'Classical.choice', 'Quot.sound'
```

## Explicit non-claims

These atoms do not formalize the scalar evidence integral, dominated
convergence, T1/T2/T3, total-variation convergence, a two-parameter
remainder, an NSR-S selection theorem, novelty, priority, or publication
readiness.  The analytic theorem remains documented separately and its
priority status remains unverified.
