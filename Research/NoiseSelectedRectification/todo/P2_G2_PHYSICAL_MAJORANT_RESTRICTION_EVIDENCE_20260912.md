# Conditional finite restriction and uniform tail evidence — 2026-09-12

Implemented in `P2NSRSPhysicalMajorant.lean`, namespace
`VPSP.P2NSRSPhysicalMajorant`:

- `restricted_majorant_tsum_ne_top`: the total envelope integral stays finite
  after choosing one subset per cell, by integral and ENNReal tsum monotonicity.
- `restricted_dominated_tsum_ne_top`: the same for an a.e.-dominated family.
- `restricted_dominated_toReal_summable`: finite ENNReal mass yields a genuinely
  summable real series via `ENNReal.summable_toReal`.
- `exists_finset_uniform_restricted_tail_lt`: for any positive ENNReal tolerance,
  one finite head controls every parameter's dominated tail. Subsets may depend
  on the parameter; the envelope and its finite budget are fixed.
- `normalized_restricted_toReal_summable` and
  `exists_finset_uniform_normalized_tail_lt`: specialize to the corrected
  noise-dependent schema. The head is chosen before `ε`, uniformly for
  `0 < ε < epsilonMax`.
- `lintegral_g_restrict_le_profileScale_mul_ownerMass` and `dominates_restrict`:
  the explicit raw cell bound and normalized a.e. domination restrict to subsets.

The finite-head argument applies
`ENNReal.tendsto_tsum_compl_atTop_zero` to the **fixed** finite envelope budget,
then bounds every parameter's tail by that budget. It does not assume the
conclusion, does not require a measurable subset for restriction monotonicity,
and does not reuse a whole owner budget once per child cell.

## Validation

Commands are run from `/home/hugo/codes/noise-selected-rectification-lean`:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSPhysicalMajorant.lean
lake build Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant
lake env lean scripts/NSRTrustedBoundary.lean
```

Focused checking has passed; each printed declaration uses only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx` or user axiom.
The focused Lake target exited 0 (1717 jobs). With the rebuilt olean and the
new explicit import/presence checks, the audit exited 0:

```text
NSR transitive trusted boundary checked 9819 VPSP declarations
```

This current audit includes the new module. The older 9776-declaration audit
did not, contrary to earlier status reports. It cannot serve as evidence for
these declarations.


## Boundary

This closes the previously attempted finite restricted-mass API subnode.
The earlier claim of a missing ENNReal comparison lemma was mistaken:
finite total, rather than automatic ENNReal `Summable`, is the correct type.

The tail theorem controls the finite-index complement of a common finite
normalized envelope. It does not use `Spec.cellBound` and does not yet prove
an owner tail, physical spatial tail, or normalized posterior theorem.
The generic fixed-physical-pointwise envelope route is now retired by
`G1_2_MINEA_MAJORANT_TRANSLATION_EVIDENCE_20260913.md`: it fails already at
an ordinary quadratic peak. Deriving a common cell-integral budget or an
envelope on rescaled normal coordinates from literal NSR-S geometry and
the promoted intrinsic `G_q` remains open. No G1/G2 parent gate is promoted.

Source SHA-256 values at verification:

- `Research/NoiseSelectedRectification/P2NSRSPhysicalMajorant.lean`: `27ccd5214b140522830a7643b5bf157335cc3880a328d1187161d5760bfb11d9`
- `scripts/NSRTrustedBoundary.lean`: `18c9be41caf24711e454375f72bc217a9ae00df76c3f2350656e45a0d601fc13`


`repeated_owner_unit_budget_is_infinite` is kernel-checked and formalizes the
repeated-owner overcount obstruction: `∑' _ : ℕ, (1 : ℝ≥0∞) = ∞`.


`product_budget_tsum_le_owner_tsum` is kernel-checked: per-owner child budgets aggregate to one owner mass before the global tsum.
