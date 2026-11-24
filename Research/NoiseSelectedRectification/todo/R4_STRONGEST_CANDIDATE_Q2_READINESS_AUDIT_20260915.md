# R4 strongest-candidate Q2-readiness audit — 2026-09-15

Status: **the stated scalar theorem package is proof-complete and reproducibly
buildable; `priority_unverified`, not submission-ready.**  This bounded audit
selects one R4 candidate for comparison with the delivery standard in
`15_one_week_q2_submission_delivery_standard_20260915.md`.  It does not
select a journal, claim novelty, claim Q2 status, or change the execution
ledger.

## Candidate selected and reason for selection

The strongest current R4 candidate is the **branch-adapted canonical law**,
Theorem `thm:branch-adapted-canonical-law` at
`manuscript/r4_coalescing_contact/main.tex`, lines 431--505.  For positive
integers `m,n`, a bounded nonnegative globally alpha-Holder prior with
`rho(0)>0`, and `0<alpha<=1`, it proves the uniform relative contact-moment
bound

```text
integral min(|y|,|y-lambda|)^alpha h_lambda(y) dy
 <= D_(m,n,alpha) H(lambda),
```

and, for `tau=delta_epsilon lambda` with `|tau|<=r_*`, compares the true
rescaled law to the explicitly normalized target which uses `rho(0)` near
the first contact and `rho(tau)` near the second.  Its TV error is at most
`eta_epsilon/(1-eta_epsilon)` with `eta_epsilon=O(delta_epsilon^alpha)`.

This is the strongest R4 candidate because, unlike the preceding
single-weight global canonical law, it remains meaningful at fixed
sufficiently small nonzero separation: the target preserves the actual
second-contact weight.  This is a comparison of scope inside the present
draft, not an originality conclusion.

## Proof and scope evidence

| Delivery question | Current literal evidence | Disposition |
| --- | --- | --- |
| Complete proof of the selected scalar statement | The manuscript supplies the theorem and proof at lines 431--505. `R4_BRANCH_ADAPTED_CANONICAL_LAW_EVIDENCE_20260915.md` gives the detailed two-half-line moment calculation, root lower bounds, exact rescaling, normalization floor, and TV estimate. | passed at the stated scalar/global-Holder scope |
| Counterexample/boundary | The preceding manuscript remark at lines 423--429 explains why the *single-weight* target fails at fixed nonzero separation. The branch-adapted theorem changes the target and retains the explicit `|tau|<=r_*` condition. | passed as a scope boundary |
| Literal missing proof needed for a broader theorem | No proof is present for a normal-form reduction, multidimensional/coarea extension, arbitrary noncompact fibre, or removal of global Holder regularity. No Lean formalization verifies this analytic moment/TV theorem; the registered R4 Lean material is calibration only. | open; none of these may be silently included in the scalar theorem |

## Independent-audit evidence

`R4_BRANCH_ADAPTED_CANONICAL_LAW_INDEPENDENT_AUDIT_20260915.md` independently
rechecks the reflection, midpoint split, order-dependent root lower bounds,
normalizer floor, and the TV factor.  Its initial radius wording was corrected
and the corrected disjointness argument was rechecked in
`R4_BRANCH_ADAPTED_CANONICAL_LAW_POST_INTEGRATION_AUDIT_20260915.md`.
The latter also checks that the current manuscript states the distinct target
law and its small-separation boundary.  Thus the independent-audit gate is
passed only for this literal scalar theorem; it supplies no priority,
novelty, journal, or submission conclusion.

## Reproducibility evidence

On this audit, from `manuscript/r4_coalescing_contact`, the following current
source replay completed with exit status zero twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The replay produced an eight-page PDF.  The current source hash was

```text
main.tex  f013b31dee3695082f9ce35a4989d0a72e225590050e03297cc9e188dbd5a21c
```

and this replay's PDF hash was

```text
main.pdf  477fb5924b452d6e52003c088e5611c5b79f16dba0460cc30c82859392074822
```

The recorded post-integration audit additionally reports embedded-font and
rendered-page checks.  The changing PDF hash relative to an earlier replay
is expected from generated PDF metadata; the source hash agrees with that
audit.  Reproducibility remains incomplete as a submission package: no
chosen journal style, final comparison table, final bibliography audit,
author metadata, or target-journal provider record is present.

## Novelty/non-subsumption gate — unsatisfied

The delivery standard requires a readable primary-source theorem-page
comparison before a priority or high-originality label.  The closest direct
lead currently has the bounded result
`R4_CONNOR_CURTIS_FARRELLY_PRIMARY_COMPARATOR_AUDIT_20260915.md`:
the Connor--Curtis--Farrelly article itself was not recovered, so all of the
positive-real integral, parameter-uniformity, normalized-law, and matching
comparisons are `unread`.  Existing comparisons to Temme, Bleistein,
Berglund--Gentz, Bennett--Howls--Nemes--Olde Daalhuis, and unique-minimum
normalized-Laplace work establish only scoped non-inclusion or methodology;
they do not prove that the branch-adapted theorem is non-subsumed.

Consequently the literal missing evidence is a readable direct primary
theorem page (or a bounded source-limited retirement) followed by a
hypothesis/conclusion table specifically comparing the branch-adapted target,
the fixed-small-separation window, and its TV conclusion.  Until this is
completed, `first`, `novel`, `high originality`, `Q2`, and
`submission_ready` are unavailable labels.

## Remaining release conditions

The earliest unsatisfied gate is the theorem-level primary comparison.  After
it, a defensible release still needs an independently checked comparison
table, a chosen journal with dated provider/category/quartile evidence, and
a journal-formatted final package.  If the recovered comparator subsumes the
selected theorem, retire it as the high-originality R4 lead or narrow it to a
calibrated case study; do not repair the status by changing claim language
alone.
