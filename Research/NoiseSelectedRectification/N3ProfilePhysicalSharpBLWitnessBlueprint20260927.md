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

## Remaining quantitative interface

A uniform `O(ε)` BL upper bound would need estimates uniform over every
unit-BL test. The existing weighted two-term theorem controls each test with
a continuous bounded normal derivative trace and therefore does not supply
such a uniform estimate for arbitrary Lipschitz tests. A `W₁` upper bound
additionally needs a finite-first-moment and transport/tail bound at the
whole-plane level. Neither upper bound is claimed here.
