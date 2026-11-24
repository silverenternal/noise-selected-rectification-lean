# R7 global log-escape COV evidence

**Date:** 2026-09-24  
**Status:** `in_progress` — geometric atoms passed; measure-level global CoV
remains open.

`R7GlobalLogEscapeCOV20260924.lean` proves for every `A > 0`:

- `escapeScalar A` is a bijection `Ioi 0 → Ioi 0` with inverse
  `unescapeScalar A`;
- the inverse absolute derivative is `A * exp (A*y)`;
- the candidate branch density
  `A*exp(A*y)/(2*sqrt(exp(A*y)-1))` is measurable;
- the actual square/sign reference has zero pushforward mass on escape fibre
  `Bool × {0}`.

The module defines `GlobalEscapeBaseCOV` as a **certificate-only interface
with no constructed inhabitant** for the missing literal equality.  It does not construct an
instance.  Therefore its consumer theorem is conditional and must not be
cited as a proved R7 reference density formula.

Verification performed:

```sh
lake env lean Research/NoiseSelectedRectification/R7GlobalLogEscapeCOV20260924.lean
```

The four exported audited declarations print only Lean's standard trusted
axioms (`propext`, `Classical.choice`, `Quot.sound`); there is no `sorryAx`.
