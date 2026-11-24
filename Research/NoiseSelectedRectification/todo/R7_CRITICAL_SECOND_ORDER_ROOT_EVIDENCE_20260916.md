# R7 critical root second-order evidence (2026-09-16)

`R7CriticalRootSecondOrderNatAtom.lean` kernel-checks the strongest leading
second-order statement obtained from the literal critical root equation:

\[
\frac{T_n-2n}{\log n}\to1.
\]

Hypotheses are explicit: `T n ≥ 0` and
`scalarLogTailPhase 1 n (1/2) (T n) = 0` for every natural `n`.

The proof uses the exact identity
\(T_n-2n=\log(1+T_n)\), the already checked root bounds
\(2n\le T_n\le4n\), and the eventual squeeze
\[
\frac{\log(2n)}{\log n}
\le \frac{T_n-2n}{\log n}
\le \frac{\log(5n)}{\log n}.
\]
Both endpoint limits are proved in Lean using the natural-cast log limit and
inversion at `atTop`.  This proves only the leading second-order coefficient;
it does not establish an additive constant or a further \(o(1)\) expansion.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalRootSecondOrderNatAtom.lean
```

The declaration's axiom print contains only `propext`, `Classical.choice`,
and `Quot.sound`; the source has no `sorry` or `admit`.  This evidence does
not alter the global trusted-boundary registration.
