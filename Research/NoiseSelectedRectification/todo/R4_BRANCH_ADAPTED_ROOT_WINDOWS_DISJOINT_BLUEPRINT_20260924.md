# R4 disjoint shrinking root windows blueprint

Date: 2026-09-24

For positive contact orders `m,n` and `L ≥ 2`, retain the existing literal
windows

```text
W_L = Icc (-r_L) r_L,       r_L = L^(-n/m),
W_R = Icc (L-r_R) (L+r_R), r_R = L^(-m/n).
```

Because both orders are positive and `L > 1`, each radius is strictly below
one.  Hence the exact closed-window budget is

```text
r_L + r_R < 2 ≤ L,
```

and therefore `r_L < L-r_R`.  This strict inequality separates the right
endpoint of `W_L` from the left endpoint of `W_R`, yielding literal set
disjointness.  The weak consequence `r_L+r_R ≤ L` is also registered for
consumers that only need a non-strict budget.

This is geometry only.  It does not split or combine integrals, give a
kernel/normalizer/H lower bound, or assemble a display-level conclusion.
