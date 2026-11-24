# R7 P1 manuscript-package gate audit (2026-09-23)

**Overall disposition: `open`; not submission-ready.**  This is the current
P1-R7-MANUSCRIPT-PACKAGE audit required by
`00_05_EXECUTABLE_CONVERGENCE_BACKLOG_20260923.md`.  It reconciles the active
source, conventional-proof audit, Lean-interface boundary, comparator matrix,
journal evidence, and a fresh local PDF build.  A clean PDF is only rendering
evidence; it does not close the proof, priority, or journal gates.

## Audit object and evidence

The active source is `manuscript/r2_beta_phase/log_tail_main.tex`, which
inputs thirteen theorem sections plus `log_tail_appendix.tex`.  Its source
SHA-256 is

```text
e80716d9b98e6a5884bd4cc1df7186ee5d56dee3833741d22c81d14b3cd9b99f
```

On 2026-09-23 HKT, from `manuscript/r2_beta_phase`, this audit ran two clean
passes into `/tmp/nsr_p1_r7_package_20260923_final/`:

```sh
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_p1_r7_package_20260923_final log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_p1_r7_package_20260923_final log_tail_main.tex
rg -n -i '\\[TODO: cite|Overfull \\hbox|Underfull \\hbox|Undefined|LaTeX Warning|Citation .+ undefined|^!' \
  /tmp/nsr_p1_r7_package_20260923_final/log_tail_main.log
pdfinfo /tmp/nsr_p1_r7_package_20260923_final/log_tail_main.pdf
pdffonts /tmp/nsr_p1_r7_package_20260923_final/log_tail_main.pdf
```

The earlier two-pass artifact had 24 A4 pages and is retained only as a
historical audit record. The current rebuilt PDF has 25 A4 pages, is
unencrypted, and every listed font is embedded and subsetted. Its SHA-256 is

```text
645bed0ad30864c869f17227f39589e996965b3b6a06f1c2501a3927701936c6
```

The appendix was reconciled after the later formal closure: it names the
current registered-replay count (13,965) and dated coverage snapshot, counts
fourteen inputs, and uses the intended claim-ledger markup. The current
two-pass PDF is the 25-page A4 artifact with SHA-256
`645bed0ad30864c869f17227f39589e996965b3b6a06f1c2501a3927701936c6`.

## Gate matrix

| Gate | Status | Current evidence and exact boundary |
| --- | --- | --- |
| Active theorem inventory and claim ledger | `completed` | `R7_MANUSCRIPT_CLAIM_LEDGER_20260914.md` inventories the exact fixed-family statements and their permitted/prohibited wording. `R7_EXACT_PROOF_ADVERSARIAL_AUDIT_20260923.md` rereads every active theorem input. |
| Conventional exact-family proof audit | `completed` | The adversarial audit marks each displayed fixed-family calculation `verified`. This is conventional analysis at the stated scopes, not an all-purpose noncompact-fibre theorem. |
| Lean physical-coordinate interface | `open` | The literal physical and tagged-natural-reference density half-`L¹` identities are now registered, and the literal successor error is identified with the equation-(49) tail. The conventional manuscript-coordinate TV laws are still not thereby formalized: the old reverse coordinate-to-physical map interface lacks a reconstruction and weighted RN/pullback identity. |
| Citation identifier resolution | `completed` | Current active `.tex` files contain 14 distinct `\\cite` keys; each is defined among the 15 `\\bibitem` keys in `log_tail_main.tex` (no missing keys). `Watanabe2001` is retained but unused, an editorial tidiness item rather than an unresolved citation. The fresh LaTeX diagnostic has no undefined-citation or `[TODO: cite ...]` match. |
| Claim-language control | `completed` | A scan of the current active source and all inputs finds no affirmative `novel`, `novelty`, `original`, `unprecedented`, `submission-ready`, or `Q2-ready` claim. Occurrences of `first` are proof-order prose. This extends the scope of `R7_CURRENT_CLAIM_LANGUAGE_AUDIT_20260915.md` to the current appendix/input closure. |
| PDF rendering and archive hash | `completed` | The current two-pass result is a readable 25-page, unencrypted A4 PDF; it has SHA-256 `645bed0ad30864c869f17227f39589e996965b3b6a06f1c2501a3927701936c6`. |
| Registered Lean replay evidence | `completed` | Latest registered-tree evidence in `05_execution_ledger.md`: `lake build FlowAArchitectureProofs` passed 9,752 jobs; trusted boundary checked 13,965 declarations; `check_nsr_trusted_boundary.sh` found no `sorry`, custom axiom, or opaque source; coverage was 531 cited / 1,102 local / 0 missing / 0 uncovered. Snapshot: `NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_tagged_l1_physical_coordinate.json`, SHA-256 `a243503da205208456cc31967a33d315030b140be973b6c9fe12578f55b441ce`. These checks do not prove the analytic manuscript claims. |
| Final theorem-level comparator | `source_limited` | `R7_FINAL_THEOREM_COMPARATOR_MATRIX_20260923.md` supplies bounded theorem-page `non-subsumed` comparisons for Hwang, Piterbarg--Fatalov, Fatalov, and Ellis--Rosen II. Athreya--Hwang and Ellis--Rosen I remain `source_limited`; no priority/non-exhaustion inference is allowed. |
| Journal / Q2 eligibility | `open` | `R7_JOURNAL_ELIGIBILITY_EVIDENCE_20260923.md` verifies only a retained JMAA scope-page artifact. Fresh publisher retrieval is `source_limited` (403), and no dated ranking-provider year/category/quartile evidence exists. Q2 and submission eligibility remain unverified. |
| Clean-commit/release archive | `open` | This audit has a reproducible temporary PDF and hashes, but the shared worktree is dirty and no single clean release commit or archival bundle was verified. |

## Required exit conditions

The package cannot advance to a submission-ready label while any `open` or
`source_limited` row remains.  The next evidence must be one of: (1) a proof
or counterexample for the actual common-reference `L1` transport edge, with
the manuscript narrowed if needed; (2) readable theorem-page recovery and
hypothesis/conclusion comparison for the two source-limited comparator routes;
(3) a dated ranking-provider record identifying target, category, year, and
quartile; and (4) a clean-commit build/archive after those substantive gates
are resolved.  This audit makes no priority, originality, Q2, editorial-fit,
or submission assertion.


## Addendum — literal posterior/candidate density closure (2026-09-23)

`R7SelectedRootDensityPartition20260923` closes the formerly missing **literal
posterior versus selected-head candidate** common-reference density calculation:
both measures have densities against `volume.prod volume`,
`physicalDensityTV = posterior(selectedHeadᶜ)`, and this functional tends to
zero along the registered positive critical-root subsequence.  This replaces
the corresponding object-level gap recorded in the table above.  It does not
prove the separate physical-posterior-to-manuscript-coordinate density
transport required to formally identify every manuscript escape-coordinate TV
law; that coordinate edge remains open.
