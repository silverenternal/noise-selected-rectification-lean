# N0 blueprint: canonical grid Taylor certificates

## Statement to formalize

Replace the temporary classical choice `(r(x),K(x)) in C(x)` by the least
integer `n(x)` for which the literal residual satisfies

\[
  \|R(z)-R(x)-DR(x)(z-x)\|
  \le (n+1)\|z-x\|^2
  \quad\text{on }B\bigl(x,(n+1)^{-1}\bigr).
\]

The selected radius is `(n(x)+1)^{-1}` and the selected remainder is
`n(x)+1`.  This is a definition from `F`; no radius, remainder, atlas, or
summability data is supplied by an interface.

## Why this route

The raw window correspondence has open radii and arbitrary real remainder
constants.  A least integer grid witness removes both noncanonicities.  It
does not by itself prove Borel measurability, but reduces that question to
the Borel status of the countable certificate layers
`{x : IsIntegerTaylorCertificate F x n}`. Once those layers are Borel, the
first-hit selector is Borel by a countable partition;
`P2NSRSDerivedLocalGeometry.measurable_canonicalTaylorCertificateIndex`
formalizes this exact implication using Mathlib's `measurable_find`. No
opaque measurable-selection choice is used.

## Inputs and failure boundary

1. A genuine `C²`-to-local-quadratic-remainder theorem must prove that every
   clean-stratum point has some grid certificate.  Mathlib's
   `map_add_eq_sum_add_integral_iteratedFDeriv` is the planned analytic
   input; merely having a strict derivative is not enough.
2. The joint continuity of the residual, derivative, and second derivative
   must prove the certificate layer Borel (preferably closed after using a
   closed-ball variant).  This is a separate theorem, not inferred from
   `Nat.find`.
3. A fixed shrink is used when passing from a closed-ball certificate to the
   strict physical tube.  The selected endpoint is never declared certified
   merely because it is a supremum.

If either item 1 or 2 fails, NSR-S retains the explicit gap; it may not
revert to caller-supplied local constants.
