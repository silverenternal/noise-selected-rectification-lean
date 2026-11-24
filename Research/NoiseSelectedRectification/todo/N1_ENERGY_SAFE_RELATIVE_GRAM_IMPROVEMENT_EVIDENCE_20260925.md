# N1 energy-safe relative-Gram improvement evidence (2026-09-25)

Scope is active second-stage N1/G2 only; preceding-stage work counts zero.

`N1EnergySafeRelativeGramImprovement20260925.lean` applies the literal
base-relative full-coordinate Gram theorem to the actual energy-safe
multiplier. Its relative multiplier constant is

```text
5^ambientDim * exp 2,
```

with no centre derivative operator norm and no Cramer-scale denominator.
This removes the first `M`-dependent determinant factor. The separate
moving-canonical/frozen-normal Gram factor in the integrated principal caller
still remains and is not claimed closed by this module.

Focused verification passes. The printed theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.
