# G2-2 countable physical-charge transport evidence (2026-09-18)

`P2NSRSCountablePhysicalChargeTransport.lean` adds the kernel-checked theorem
`measure_canonicalOwnedPhysicalBase_restrictedAllocation_le_tsum_of_local_charge_bounds`.
For any countable measurable rectangle family, canonical disjointification gives
an exact `ENNReal` tsum decomposition of the restricted physical base.  If each
piece has a supplied local charge upper bound, monotonicity of `ENNReal.tsum`
transports those bounds to the global physical-base measure without an overlap
factor.

The theorem intentionally retains the local geometric charge inequalities as a
premise.  It therefore closes the countable accounting step but does not prove
the missing NSR-S allocated-piece image realization or the nonlinear area
identification required for G2-1/G2-2.

The same module now also provides the finite-head corollary
`measure_canonicalOwnedPhysicalBase_restrictedAllocation_le_sum_of_local_charge_bounds_of_eventually_empty`.
Under an explicit eventual-emptiness hypothesis on the rectangle family, the
finite one-time decomposition and pointwise local bounds give a finite `Finset`
sum bound.  This is the exact head estimate needed before a separate tail
argument; it introduces no overlap multiplicity.  Its local charge inequalities
remain hypotheses and are not derived from NSR-S allocation.

Validation:

```text
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCountablePhysicalChargeTransport.lean
lake build FlowAArchitectureProofs
```

Both pass; `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound` (no `sorryAx`).
