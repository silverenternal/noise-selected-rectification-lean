# R7 critical Mellin exact-constant evidence

`R7CriticalMellinExactConstantAtom.lean` formally identifies the constant left
open by `R7CriticalMellinRemainderTailAtom.lean`.  With

\[
r(t)=t^{-1/2}(1+t)^{-1/2}-(1+t)^{-1},
\]

the kernel-checked declaration
`criticalMellinLogRemainder_integral_eq_log_four` proves

\[
\int_{(0,\infty)} r(t)\,dt=\log 4.
\]

The proof uses the finite-head primitive

\[
F(t)=2\log(\sqrt t+\sqrt{1+t})-\log(1+t),
\]

proves `F' = r` on `(0,∞)`, supplies the right limit at zero, proves the
finite `Ioc` integral identity, and proves `F(t) → log 4` as `t → ∞` through
the elementary square-root ratio limit.

Scope: this is only an exact scalar Mellin-remainder integral.  It does not
prove actual-normalizer gap convergence, a probability law, total variation,
a matrix/nonlinear extension, novelty, or publication readiness.

Validation command:

```sh
lake env lean R7CriticalMellinExactConstantAtom.lean
```

The file ends with `#print axioms` for all public declarations; the target
proof reports no axioms beyond Lean's trusted foundations.
