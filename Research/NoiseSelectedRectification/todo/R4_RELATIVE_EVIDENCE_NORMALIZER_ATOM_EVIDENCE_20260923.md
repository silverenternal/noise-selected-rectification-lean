# R4 relative-evidence normalizer atom (2026-09-23)

`R4RelativeEvidenceNormalizerAtom20260923.lean` closes the normalization
edge isolated by the active R4 moving-parameter proof plan.  For integrable
real densities `f` and `g`, it proves

```text
∫ |f - g| ≤ theta * ∫ g
---------------------------------
(1 - theta) * ∫ g ≤ ∫ f.
```

Consequently, if `theta < 1` and the reference evidence is positive, the
actual evidence is strictly positive.  The proof uses the Bochner integral
triangle inequality and the exact integral-of-a-difference identity; it does
not assume positivity of either function for the lower-bound theorem.

For the R4 application, set `f(y) = rho(delta*y) h_lambda(y)` and
`g(y) = rho(0) h_lambda(y)`.  Once the independently required relative
moment estimate supplies the displayed `L1` hypothesis, this gives exactly
the actual-normalizer floor needed before dividing by the physical evidence.

Focused validation:

```text
lake env lean Research/NoiseSelectedRectification/R4RelativeEvidenceNormalizerAtom20260923.lean
```

The focused replay succeeds.  Its two exported declarations print only the
standard Lean foundations `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorryAx`, local axiom, or opaque declaration.  The atom does not
prove R4's global kernel relative-moment estimate, the normalized `L1`/TV
inequality, a moving-parameter limit, or any manuscript-level conclusion.
