# R7 exact critical-root selection blueprint

**Stage:** 00 theorem design. **Status:** passed locally.

## Target

Remove the externally supplied assumptions

```text
∀ n, 0 ≤ T n
∀ n, scalarLogTailPhase 1 (n : ℝ) (1 / 2) (T n) = 0
```

by constructing a sequence with exactly those parameters and indices.

## Atomic proof

For every real `L ≥ 0`, use the interval

```text
[0, exp (4 * (L + 1)) - 1].
```

At zero, the phase equals `-2L`.  At the right endpoint, `log (1+b)`
collapses exactly to `4(L+1)`.  Writing `y=2(L+1)`, the elementary bound
`1+y ≤ exp y` gives

```text
(1+y)^2 ≤ exp y * exp y = exp (4(L+1)),
```

which is stronger than the required right-end sign.  Apply the existing
continuous intermediate-value atom.  Then use the existing strict monotonicity
at `d=1`, `beta=1/2` to prove uniqueness on the physical half-line.

Finally choose the unique root at `L=n` for every natural `n` and export its
nonnegativity, exact root equation, and combined certificate.

