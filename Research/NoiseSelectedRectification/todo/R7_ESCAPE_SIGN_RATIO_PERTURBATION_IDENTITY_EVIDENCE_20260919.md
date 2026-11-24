# R7 escaped sign-ratio perturbation identity (2026-09-19)

`R7EscapeSignRatioPerturbationIdentity20260919.lean` is a kernel-checked
algebraic interface for the two-sided cutoff criterion. For positive base
branch masses `A,B` and additive errors `ePlus,eMinus`, with both denominators
explicitly positive, it proves

```text
(A+ePlus)/(A+B+ePlus+eMinus) - A/(A+B)
  = (ePlus*B - A*eMinus) /
      ((A+B+ePlus+eMinus)*(A+B)).
```

The named version rewrites the same result through `positiveSignMass`. This
isolates the exact cross-error numerator used to turn uniform `o(M)` branch
errors into a sign-ratio error. It is finite algebra only: it does not prove
the R7 Gaussian cutoff estimate, Borel coefficient replacement, or a general
NSR-S theorem. R7 therefore remains `priority_unverified`.

Validation: `lake env lean Research/NoiseSelectedRectification/R7EscapeSignRatioPerturbationIdentity20260919.lean` passed on 2026-09-19. The module is registered in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.
