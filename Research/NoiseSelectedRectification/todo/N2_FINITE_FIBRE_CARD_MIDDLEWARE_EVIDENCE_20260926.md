# N2 finite-fibre cardinal middleware (2026-09-26)

`N2FiniteFiberCardMiddleware20260926.lean` proves
`VPSP.N2FiniteFiberCardMiddleware20260926.tsum_le_constant_owner_budget_of_finite_fiber_card`.

For a countable owner type and label `label : ℕ → ι`, assume each fibre
`label ⁻¹' {alpha}` is finite and its extended cardinal satisfies
`↑(ENat.card fibre) ≤ C`. The theorem derives

```
∑' n, sliceMass n ≤ C * ∑' alpha, ownerMass alpha
```

from the pointwise owner charge `sliceMass n ≤ ownerMass (label n)`.
The proof rewrites each fibre's constant ENNReal tsum using
`ENNReal.tsum_const`, then invokes the existing weighted multiplicity budget.
It is purely combinatorial and introduces no geometric inference: the current
NSR promoted allocation still has no theorem establishing either finite fibres
or a uniform `C`. Therefore `N2_UNIFORM_FIBRE_CARD` remains blocked, but any
future F-side finite-to-one or bounded-incidence certificate can call this
middleware directly.

Focused validation: `lake build Research.NoiseSelectedRectification.N2FiniteFiberCardMiddleware20260926` passes.
