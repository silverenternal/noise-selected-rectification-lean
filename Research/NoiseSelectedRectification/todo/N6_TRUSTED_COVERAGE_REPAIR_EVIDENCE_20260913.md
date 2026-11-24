# Trusted coverage repair evidence

Blueprint: `todo/N6_TRUSTED_COVERAGE_REPAIR_BLUEPRINT_20260913.md`.

## Coverage and implementation

The initial ledger-source scan found 24 cited Lean modules outside the local
source import closure of `scripts/NSRTrustedBoundary.lean`. Consequently,
earlier 9895-declaration audit results did not include this group. Local
axiom-printing checks were separate evidence, not coverage by that audit.

All 24 modules and the new `P2ActualResidualProbabilityLaw` module now have
Lake roots, explicit audit imports, and module-presence guards. The audit
also requires the new actual periodic weak-law theorem, child-budget
summability theorem, and full-index multiplicity obstruction by name. Its
axiom traversal still checks every loaded `VPSP` declaration and all of its
transitive proof dependencies, allowing only `propext`, `Classical.choice`,
and `Quot.sound`.

`scripts/NSRAuditCoverage.py` checks literal backtick Lean citations in the
ledger against the audit's local source import graph. It fails on missing or
uncovered cited files. It does not claim coverage of uncited scratch files
or validate mathematical hypotheses. The kernel audit remains separate.

## Executed validation

- `todo/N6_TRUSTED_COVERAGE_BUILD_20260913.log` records the exact Lake commands:
  23 existing targets, then the updated owner-multiplicity and new actual-law
  targets. Both completed with exit 0 (8812 and 8790 dependency jobs,
  respectively, including cached/replayed jobs). These are targeted builds,
  not a new whole-repository build. Existing unused-variable linter warnings
  in some supporting modules remain visible in the log.
- `todo/N6_TRUSTED_COVERAGE_CHECK_20260913.log` records
  `lake env lean scripts/NSRTrustedBoundary.lean`: exit 0, **10081 VPSP
  declarations**, no disallowed axioms.
- `todo/N6_TRUSTED_COVERAGE_NEGATIVE_CHECK_20260913.log` records a temporary
  audit copy with only the `G4OperatorClosureAtom` import removed. It fails
  with the expected missing-module error. The repository audit was not
  modified by this negative check.
- `todo/N6_TRUSTED_COVERAGE_SNAPSHOT_20260913.json` records source-coverage
  counts and SHA-256 values for the final ledger, checklist, task JSON,
  cited sources and audit scripts. The final scan covers 41 cited Lean sources,
  with 466 local sources in the import closure, no missing files and no
  uncovered citations. Regenerate from the repository root with:

```sh
python scripts/NSRAuditCoverage.py --output Research/NoiseSelectedRectification/todo/N6_TRUSTED_COVERAGE_SNAPSHOT_20260913.json
```

The coverage CLI was also exercised on temporary synthetic repositories:
an existing but unimported citation fails, an imported citation passes, and a
missing cited source fails. All three expected outcomes are recorded in
`todo/N6_TRUSTED_COVERAGE_SCANNER_CHECK_20260913.json`. These fixtures test the
coverage checker, not mathematical results. Project JSON parsing, ten-gate
order/status agreement, literal evidence-path resolution and
`git diff --check` passed after the ledger corrections.

## Mathematical and documentation scope

The actual positive-noise posterior normalization was already proved in
`P2NSRSGaussianPriorCompatibility.lean`. The new
`P2ActualResidualProbabilityLaw.lean` uses it to package the actual posterior
and derive the periodic witness's weak topology limit without extra
probability or BL premises. Old reassembly documents and the ledger now
distinguish this from the genuinely missing general rescaled limits.

Historical allocation-build logs include a missing dependency OLean. Later
successful root-directory checks do not justify attributing every old failure
solely to the working directory; the corresponding evidence was corrected.

No G1/G2/G3/G4 parent gate is promoted by this coverage repair. General
coarea, physical budgets, and uniform-in-time limiting estimates remain
separate mathematical obligations.
