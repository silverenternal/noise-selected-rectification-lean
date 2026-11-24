# Trusted coverage repair blueprint

The execution ledger cites 24 existing Lean source files outside the source
import closure of `scripts/NSRTrustedBoundary.lean`. The historical count of
9895 declarations therefore does not audit their declarations. Their local
checks remain valid evidence, but cannot be described as part of that run.

## Implementation and acceptance

1. Register these cited modules as Lake roots and import them in the trusted
   boundary script. Retain all previous imports and checks.
2. Add a module-presence assertion for this group, in addition to the existing
   declaration checks. Continue traversing every loaded `VPSP` declaration's
   transitive axioms, permitting only `propext`, `Classical.choice`, and
   `Quot.sound`.
3. Build the specific module targets from the repository root, producing the
   OLean dependencies through Lake. A source check without `-o` does not
   produce an importable artifact. A successful check after artifacts exist
   does not establish why an earlier command failed.
4. Run the expanded audit, then verify that every literal Lean source cited
   in the ledger is reachable in its source import graph. Record the exact
   checked snapshot and command outcomes; do not promote mathematical gates.

The audit is not a proof of absent geometric premises, and does not include
uncited scratch files. A missing import, failed build, unexpected axiom, or
unresolved cited file fails this repair's acceptance criteria.
