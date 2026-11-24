# R7 critical equation-(17)-like density evidence

Module: `R7CriticalEquation17LikeDensity20260924.lean`.

The module defines the exact Lean target shape and proves
`fullEscapeReferenceDensity_critical_eq_equation17LikeDensity`. The proof
starts from the registered actual escape-reference fibre equality, unfolds the
positive-carrier definition, rewrites `r7PhysicalNormalizerInv` using the
checked `Zphys`/`K` identity, and rewrites the critical coefficient as
`exp(-t/2)*sqrt(1+t)` at `t=exp(A*r)-1`.

This establishes only internal Lean equality to a deliberately named
equation-(17)-like density. It leaves TeX target/reference and source
parameter/index alignment open, and makes no limiting claim.
