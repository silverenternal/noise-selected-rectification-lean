# R4 moving algebraic-kernel integrability blueprint

Date: 2026-09-24

## Scope

For the literal prelude kernel
`h m n l y = exp (-(y^(2m) (y-l)^(2n))/2)`, prove finite Lebesgue mass under
the manuscript's positive-order assumptions `0 < m`, `0 < n`.  This is only
the normalizer-finiteness producer for display (13); it does not prove the
relative moment bound, positive normalizer, branch weight integrability, or
display (14).

## Checked construction

Set `R = |l| + 1`.  On `{y | R ≤ |y|}`, both `|y|` and `|y-l|` are at least
one.  Positivity of the orders gives
`y^2 ≤ y^(2m)` and `1 ≤ (y-l)^(2n)`, hence

```text
h m n l y ≤ exp (-(1/2) y^2).
```

The Gaussian is integrable.  On `Icc (-R) R`, `h` is continuous, so it is
integrable on that compact set.  The union of those two measurable sets is
all of `ℝ`, and `integrableOn_union` supplies global integrability.

## Minimal-condition audit

The module deliberately states the manuscript's `m,n > 0` range.  For the
bare integrability assertion the necessary obstruction is only `m=n=0`:
then `h = exp (-1/2)` is a positive constant and is not integrable.  Cases
with exactly one zero order are integrable but require a different one-contact
tail argument; no stronger claim is silently packaged here.
