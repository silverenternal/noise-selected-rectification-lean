# N2 Bochner-to-ENNReal COV bridge (2026-09-26)

`N2BochnerToENNRealCOVBridge20260926.lean` proves
`lintegral_ofReal_eq_of_integral_eq`.  Given integrable real-valued functions,
a.e. nonnegativity, and an equality of their Bochner integrals, it converts
that equality to an equality of `ENNReal.ofReal` lintegrals.  The theorem uses
Mathlib's `ofReal_integral_eq_lintegral_ofReal` and has only the standard
trusted axioms.

This is a typed analytic bridge only.  It does not turn the current real COV
identity into an ambient volume identity without supplying nonnegative
integrability, and it does not prove Hausdorff/zero-fibre transport.

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N2BochnerToENNRealCOVBridge20260926.lean
```
