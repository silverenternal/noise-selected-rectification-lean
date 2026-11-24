# QTDS Lean-supplement consistency decision

> **Historical snapshot, superseded for current routing (2026-11-25).** The
> single-figure source, old archive names and completed checkboxes below do
> not identify or approve the current manuscript. Use the active [QTDS task
> table](../submission/todo.json), the current working-review draft under
> `../../outputs/QTDS_Submission_Package/working-review-draft/`, and the
> current author confirmation and portal-mapping records. The current review
> package is not an upload package. No independent review, author approval or
> Lean owner sign-off is implied. Historical evidence below remains intact.


**Status (superseded record):** the 2026-09-24 editorial decision below recorded **Path B**. On 2026-10-23, the user instructed that the Lean proof companion must be prepared as part of the QTDS submission. The staging path at that time was **Path A — prepare Online Resource 1**, with author and Lean-workstream-owner approval, contact metadata, and clean-checkout reproduction still pending. This instruction authorizes packaging work, not a claim that any coauthor or Lean owner has signed off.
**Historical scope:** this record described submission consistency and did not itself establish a new formal claim, theorem, proof, or example.

## Why this decision is required

QTDS requires every uploaded supplementary file to be identified in the
manuscript as an `Online Resource` with a caption.  The earlier working source
made formal-supplement claims without identifying a frozen archive.  Those
claims, including the dedicated formal-verification section, have been removed
from the current submission manuscript.  This record preserves the historical
audit without turning separately owned Lean work into an implied QTDS upload.

## Path selection and approval gates

### Path A — upload a frozen formal supplement

Use this path only if the authors and Lean-workstream owner jointly approve
the exact archive and its relationship to the statements above.

Before upload, record all of the following in the author form and final log:

1. Archive filename, checksum, source commit, and the exact Lean commands
   verified in a clean checkout by the Lean workstream owner.
2. A standard-format reader-facing file inside the supplement that gives the
   article title, *Qualitative Theory of Dynamical Systems*, final author
   names, affiliations, corresponding-author email, contents, and a concise
   caption.
3. An author-approved revision of `../en/main.tex` that calls the archive
   `Online Resource 1` (or the assigned consecutive number), names it
   unambiguously, and gives its caption.  The revision must not extend the
   mathematical claims beyond the pre-2026-08-24 boundary.
4. A final check that every module name and every stated coverage limit in the
   paper matches that frozen archive exactly.

### Path B — historical no-supplement decision (superseded)

This was the previously recorded path. It is no longer the active staging instruction. The editorial-only revision of `../en/main.tex`
removes every Lean and formal-supplement reference, including module names,
commands, coverage assertions, and the dedicated formal-verification section.
The analytic hypotheses, statements, estimates, proofs, and scope boundary
are unchanged.  The final author-side source-bundle check must confirm that
this remains true.

## Sign-off record

- Current staging path: [x] A — prepare frozen supplement / [ ] B — no supplement (superseded)
- Author approval of exact Path A archive: pending; not implied by the user's preparation instruction
- Final prepared candidate (Path A only): `QTDS_Online_Resource_1_Lean_Source_Candidate.zip`, SHA-256 `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`; frozen source commit `690d2458396f120725b139c5a317c2731fa7aecf`. This identifies the prepared candidate only; it is not an approval.
- Lean-workstream owner who checked the archive (Path A only):
- Author who approved the final manuscript-side consistency edit:
- Author who checked the final uploaded PDF and source bundle:
- Date of final QTDS supplementary-rule recheck:
