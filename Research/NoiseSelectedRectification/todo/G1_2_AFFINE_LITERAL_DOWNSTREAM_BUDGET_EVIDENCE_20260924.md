# G1-2 affine literal downstream budget: evidence (2026-09-24)

Source: `G1_2AffineLiteralDownstreamBudget20260924.lean`.

Status: **focused Lean replay passed.**

The module is intended to prove four declarations:

1. `affineTranslatedRawPairMass_le_budget`: exact same-pair physical mass is
   bounded by the same-index tangent Gaussian budget;
2. `tsum_affineTranslatedRawPairBudget_ne_top`: the literal affine `G_q`
   budget makes the exact downstream budget finite;
3. `affineTranslatedRawDownstreamBudgetSpec`: these objects instantiate
   `P2UniformCellIntegralBudget.Spec (Nat × Nat)`;
4. `exists_finset_affineTranslatedRawPairMass_tail_lt`: the exact physical
   masses inherit the downstream finite-head tail conclusion.

Focused command:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G1_2AffineLiteralDownstreamBudget20260924.lean
```

It completed with exit code zero on 2026-09-24.  Every printed declaration
reported exactly the permitted foundational axioms:

```text
propext
Classical.choice
Quot.sound
```

No `sorry`, custom `axiom`, or `opaque` declaration occurs in the module.
`git diff --check` passed for the Lean source and its three records.  Source
SHA-256:

```text
40b915dd14a5b10e1a52a4020eeccd40ff89e6f2dc713c9f8ec5578812e77eb4
```

The module is now registered.  The aggregate build completed 9,991 jobs; the
trusted source scan passed, and the transitive trusted-boundary audit checked
16,307 VPSP declarations.  The scoped affine atom is passed; generic G1-2
remains open for the actual noise-dependent physical/posterior density.

The semantic audit is
`G1_2_AFFINE_LITERAL_DOWNSTREAM_BUDGET_SEMANTIC_AUDIT_20260924.md`.
