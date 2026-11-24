# G3 finite-noise affine-chain blueprint (2026-09-13)

## Scope
Compose two affine post-processings of the finite-noise normalized observable. The result is a local calculus atom: under the existing centered-source hypotheses, `c * (a * P + b) + d` has the chain-rule derivative and is continuous at the reference time.

## Boundary
This theorem is conditional on the finite-noise hypotheses already exposed by `normalizedEnergyLikelihood_centered_and_continuousAt`. It supplies no uniform-in-noise estimate, evolving fibre construction, zero-noise limit, or global weak PDE identification.

## Acceptance
Focused Lean compilation succeeds without `sorry`; `#print axioms` contains only the standard trusted axioms. Record the result in the execution ledger while leaving G3 blocked.
