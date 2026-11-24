# Transverse nonsine periodic witness: full Gaussian evidence (2026-09-27)

**State: passed for the explicit perturbed profile; not promoted to a general
profile theorem.**

For the physical residual with transverse profile

```text
g(t) = sin(pi*t) + sin(pi*t)^3,
F_g(s,h) = (h*g(s), h*(h-1)),
```

the registered modules prove the complete three-piece decomposition into the
sheet, the countable isolated-root tubes, and the cemetery.  The isolated
scaled kernels converge with the same positive summable coefficient as the
sine model; the perturbed physical energy dominates the sine energy, so the
cemetery exponential estimate transfers.  The sheet rescaling has an
epsilon-independent ratio in `[0,1]`, and its first normal variation is odd,
so its integrated first correction vanishes.

`N2PeriodicPerturbedFullEvidenceSecondOrder20260927.lean` then proves the
actual full Gaussian evidence expansion

```text
E_g(epsilon) = L_g * epsilon + A * epsilon^2 + o(epsilon^2),
```

with `L_g > 0` and `A > 0`, where `A` is the explicit summable isolated-root
coefficient.  This is a second concrete nonlinear periodic witness, not an
identification with the original canonical least-grid allocation and not a
general periodic-profile or unrestricted NSR-S theorem.

Verification: focused Lean compilation passes; the final remainder declaration
uses only `propext`, `Classical.choice`, and `Quot.sound`.

