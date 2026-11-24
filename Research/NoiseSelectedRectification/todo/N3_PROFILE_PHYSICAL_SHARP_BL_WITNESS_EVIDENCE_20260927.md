# Periodic-profile physical posterior: sharp BL witness

## Proven result

`N3ProfilePhysicalSharpBLWitness20260927.lean` uses the actual whole-plane
Gaussian posterior for `PeriodicSimpleRootProfile`, not a proxy allocation.
Its fixed test is

\[
f(s,h)=\tfrac12\arctan h.
\]

Lean proves `IsUnitBoundedLipschitz f`. It also proves the exact observable
first-order asymptotic

\[
\lim_{\varepsilon\downarrow0}\frac{\mathbb E_{\Pi_\varepsilon} f}{\varepsilon}
 =\frac{\pi}{8}\frac{A}{L}>0,
\qquad
 A=\sum_i\frac{e^{-(a_i^2+1)/2}}{|g'(a_i)|},
\quad L=\texttt{profileSheetFirstCoefficient}.
\]

The limiting sheet law integrates this test to zero. Thus the proof gives a
strictly positive eventual linear lower bound for the discrepancy of this
one certified unit-BL observable. More generally, every function that bounds
the absolute discrepancy uniformly over all unit-BL tests must eventually be
at least `(π A/(16 L)) ε` (`every_unitBL_envelope_eventual_linear_lower`).
This is a lower bound for any dual BL distance defined by that supremum; the
file does not introduce a separate metric object or claim its exact limit.

## Verification

Focused command from repository root:

```text
lake env lean Research/NoiseSelectedRectification/N3ProfilePhysicalSharpBLWitness20260927.lean
```

Exit code 0. The printed axioms for the unit-BL certificate, exact limit,
eventual lower bound, and envelope theorem are only `propext`,
`Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, or new `axiom` occurs
in the file.
The module is registered in `lakefile.lean`; the post-registration complete
`lake build` passed 10,453 jobs. The 14-page manuscript now states the
exact observable limit as a corollary, without claiming a uniform upper rate.

## Remaining quantitative interface

A uniform `O(ε)` BL upper bound cannot be read from the fixed-test weighted
two-term theorem, which assumes a continuous normal derivative trace. It
was subsequently proved by the separate, test-uniform argument in
`N3ProfilePhysicalUniformBLRate20260927.lean`; together the two modules give
exact `Θ(ε)` dual BL order. A `W₁` upper bound still needs a separate
unbounded-test moment and transport/tail argument and is not claimed.
