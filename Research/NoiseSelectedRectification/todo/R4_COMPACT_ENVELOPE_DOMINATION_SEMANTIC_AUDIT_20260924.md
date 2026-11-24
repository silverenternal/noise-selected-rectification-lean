# R4 compact envelope domination semantic audit

Date: 2026-09-24

`R4CompactEnvelopeDomination20260924.lean` proves, exactly for `0 <= L <= 2`
and `alpha >= 0`, the pointwise statement

```text
|y|^alpha * h m n L y <= compactEnvelope m n alpha y.
```

It then proves the sole corollary

```text
Integrable (fun y => |y|^alpha * h m n L y) volume
```

under additionally `m > 0` and `n > 0`, by domination by the already
integrable `compactEnvelope`.  The theorem concerns the literal `|y|`-weighted
kernel.  It has no `H`, no quotient, no normalized expression, and no
downstream numerator, denominator, display (13)/(14), probability, TV,
asymptotic, priority, or submission conclusion.
