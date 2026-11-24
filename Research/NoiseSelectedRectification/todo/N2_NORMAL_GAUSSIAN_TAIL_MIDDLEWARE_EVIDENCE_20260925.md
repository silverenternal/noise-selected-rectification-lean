# Epsilon-independent normal Gaussian tail middleware (2026-09-25)

`P2NSRSNormalGaussianTailMiddleware20260925.lean` proves

```text
Tendsto (fun n : ℕ => ∫ u in (closedBall 0 n)ᶜ, f u ∂μ) atTop (𝓝 0)
```

for every integrable real `f` on a Borel normed space.  It uses the antitone
set-integral theorem and the fact that integer-radius closed balls exhaust the
space.  Instantiating `f` with the NSR-S normal-scale envelope gives an
epsilon-independent noncompact normal-tail bound tending to zero.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSNormalGaussianTailMiddleware20260925.lean
```

Both declarations have trusted dependencies only `propext`,
`Classical.choice`, and `Quot.sound`.  The result is a normal-coordinate tail
statement; it does not identify physical allocation complements with normal
ball complements.  That transport remains an explicit N2/N3 obligation.
