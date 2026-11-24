# QTDS working manuscript: proof-preserving compaction audit

This is an editorial inspection, not an independent mathematical review or
author approval. It concerns the working manuscript under
`outputs/QTDS_Submission_Package/working-review-draft/`. The 46-page review
PDF inspected was SHA-256
`0ffaeae2fc9073719871f1da79c06e81b9bb749f1e6532869c88cad4a25946ec`;
`main.tex` was being revised concurrently, so the section labels and quoted
opening/closing words below are safer anchors than fixed line numbers. The
first proof-capable compact manuscript remains subject to actual independent
review. None of the reductions below is needed for mathematical validity,
and no QTDS page limit was inferred.

## Recommended first pass: remove duplicated explanation, preserve proofs

| Area | Concrete intervention | Preserve / dependency audit |
|---|---|---|
| Section 8, proof of `prop:posterior-assembly` and `thm:global-selection` | After the quotient proof, replace the paragraph beginning “To spell out the tightness step” and ending “exactly those of Theorem…” with a short forward reference to `prop:compact-containment`. This paragraph repeats the explicit tail argument in Section 9. | Keep `eq:evidence-asymptotic`, the sheet/root/complement estimates, the bounded-continuous numerator argument, and the root-cell posterior bound. Keep Section 9's explicit compact-containment proof and the subsequent fixed-`eps_0` subfamily argument. |
| Section 9, `sec:assembly-details` | Delete the final paragraph beginning “For completeness, let `phi` be bounded and continuous” through the sentence ending “without relying on an unnamed compactness theorem.” The numerator limit and quotient are proved immediately before in Section 8. | This paragraph introduces `eq:numerator-limit`, which has no references in the current inputs; verify again before deleting. Keep the inequalities `eq:sheet-tail` and `eq:root-tail`, the `B_g(N)` definition, Proposition `prop:compact-containment`, and the fixed-interval tightness repair. |
| Section 10, `sec:assumption-boundaries` | Condense the four explanatory paragraphs to one paragraph naming the three independent roles: separation yields packing, common coercivity gives a uniform cell bound, and the exterior gap suppresses unallocated low-energy mass. Retain the pointer to `prop:escaping-sharpness`. | These hypotheses and the explicit counterexample are mathematical boundaries, not discretionary prose. Do not state the three conditions are individually necessary merely because they are used by this proof. |
| Section 11, `sec:coefficient-template` | Remove the full repeated normal-substitution computation, P1–P5 list and generic codimension discussion, or replace the section with one short paragraph referencing the already displayed sheet calculation and `lem:geometry`. Section 7 already computes `J_S`, and Section 8 derives the Gaussian coefficient and domination. | There are no current references to the section label. Section 13 refers to “the five proof obligations listed after the proof”; remove or rewrite that sentence if the list is removed. Keep the actual estimates and constants in Sections 6–9, not merely a coarea citation. |
| Section 13, `sec:analytic-position` | Merge its first paragraph's fixed-positive-noise conditioning caveat into the conclusion or the literature comparison, then delete the remaining repeated discussion of normal rescaling, tails and fixed-time pushforward. | Keep the caveat that unconditioning is justified in the simultaneous small-noise limit, not for every fixed positive noise; this is already stated in the path-theorem proofs and can be signposted. No current `\ref` targets this section label. |
| Introduction and conclusion | Keep one early dynamical roadmap with `H_g`, finite and supercritical path limits, and the distinction between random initial data and random forcing. Once the above proof architecture is reduced, condense rather than repeat the same sheet-tail/root-tail explanation in both places. | Do not omit the actual target law, the complete profile hypotheses, the same-parameter likelihood in QT12, the finite-time window, the parity indexing or the caveat that local flip scaling has prior antecedents. Do not upgrade the unreviewed QT12 candidate to a final accepted claim. |

This pass is plausibly worth roughly 1–3 pages of the current layout, not a
guaranteed page count. A practical **review target** is approximately 43–45
pages if no mathematics is cut. Rebuild before making any page or layout
claim. Formatting differences, floats, and additions from source audit may
change the result.

## Appendix A: a substantive scope decision, not a bulk deletion

The appendix occupies approximately review-PDF pages 30–36 and contains
several overlapping entrance and basin corollaries. It cannot safely be
removed solely because similar statements occur earlier:

- `prop:compact-base-entry`, `prop:compact-base-boundary`,
  `prop:uniform-bounded-family` and `cor:global-selected-basin` are used by
  later proofs, including the explicit eventual-entrance and boundary-layer
  estimates. The introduction currently refers to
  `cor:eventual-entrance-law`.
- `cor:basin-capture`, `cor:finite-entrance` and
  `cor:uniform-post-entrance` have formulations under admissibility without
  assuming global boundedness of `g`; the exact-basin and bounded-family
  results do assume global boundedness. Replacing one by the other silently
  changes the theorem class. `cor:basin-capture` also supplies the concrete
  rectangles used in the latter two proofs.
- `cor:selected-local-basin` states a local staying-set and a strictly
  positive selected mass. It is not textually referenced elsewhere, but
  deleting it would still discard a mathematical consequence; retaining or
  omitting it is an editorial scope choice, not a proof-preserving cleanup.
- The smallness of `mu_{g,eps}(A^c)` at fixed noise and the different
  quantifiers for finite entrance, eventual entrance and uniform-in-time
  neighbourhood control must remain explicit wherever any of these results
  are retained.

For a stronger reduction after human review, an author could combine only
the overlapping bounded-profile lemmas into a single proposition with a
single proof, then retain the separate unbounded-profile claims and proofs
that the final story requires. That is a mathematical rewrite requiring a
fresh assumption/quantifier audit and updated references, not a mechanical
deletion. Moving the whole appendix to an external supplement would likewise
alter the promised self-contained article and must be an explicit author
decision.

## Material that should not be compacted away

Keep the full statements and proofs of global normalization and the normal
law, the exact basin and parity arguments, the finite-window path theorem,
the arbitrary supercritical diagonal proof and its uniform annulus bound,
and the sub-noise proof that excludes **all** earlier hits. Keep the
candidate QT02/QT03/QT12 proofs and the QT11 supporting result in the review
snapshot until the recorded scope decision and independent review are closed.
The new qualitative continuous-profile selection criterion is not identical
to the quantitative isolated-root-cell theorem; the QT12 moving likelihood
must use the same parameter as its map.

Preserve the literature comparison, especially the identical scalar-map
antecedent of Martin–Tang–Chialvo and the Joannides–Le Gland report's compact
constant-rank theorem, discussion of mixed-dimensional components and
noncompact example. Its 2002 published version remains unverified. The
1999 report's possible rank/manifold wording issue belongs in the independent
reader packet unless and until an expert resolves it; it is not a basis for
asserting a defect in the journal article.

After any edit, update all affected links and cross-references, compile the
exact source package to stability, compare the reviewed PDF and figure
hashes, inspect affected pages and title/abstract/cover letter, and issue a
new version for the independent reader. Model-assisted editing does not
replace that reader or the authors' final approval.
