# QTDS full-manuscript consistency pass

Date: 2026-09-27. Scope: `../en/main.tex` and its compiled PDF, not Lean or
the second-stage proof workstream. This is editorial and internal mathematical
consistency checking, not independent human referee review.

## Checks performed

- Read the introduction, all theorem/proposition/lemma/corollary statements
  and their nearby proofs, the noncompact assembly, related-work comparison,
  conclusion, and both appendices against the claimed regime and hypotheses.
  The source contains 36 such formal statements, including 11 theorems.
- Checked the finite-window and supercritical path statements against the
  figure, time-regime table, abstract, cover-letter claims, and conclusion.
  The objects remain deterministic iterates of selected initial conditions;
  no invariant or randomly forced dynamics is claimed.
- Checked every `ref`/`eqref` target and citation key against source labels
  and the nine bibliography entries: no missing or duplicate label, missing
  citation key, or unused bibliography entry was found.
- Compiled the minimal `en/main.tex` plus `figures/Fig1.pdf` package twice.
  The result is 31 A4 pages; the second pass has no undefined-reference,
  citation, overfull-box, or underfull-box warning. All pages were screened
  in a contact sheet; the opening, figure/regime table, and references were
  inspected at higher resolution. No clipping or visibly broken glyph was
  found. This does not approve an eventual author-modified upload archive.

## Corrections made in the source

1. Made the selection hypotheses explicit in the finite-time image result,
   the selected parity theorem, the global allocation statements, and the
   appendix selected-law corollaries. The bounded-profile-only basin and
   boundary estimates now state their continuity/boundedness assumptions
   directly rather than relying on `in addition` or distant context.
2. Changed the finite-window path parameter from `T<infinity` to
   `0<T<infinity`, because `C([0,T],R^2)` is otherwise undefined for
   negative `T`. The supercritical theorem still correctly excludes `t=0`.
3. Defined the direction symbols `b_g` and `v_g` before the introduction's
   time-regime table. Corrected its related-work discussion to avoid implying
   an unverified conjugacy claim about Yang--Deng.
4. Replaced a reference to "four verified inputs" by the five obligations
   actually listed later, and separated the *assumed* exterior gap from the
   Gaussian-tail and physical-allocation bounds *derived* from it.
5. Corrected the Au--Graham--Thiery bibliography page range from 757--784
   to 757--782; Crossref and OpenAlex independently give 757--782 for DOI
   `10.1093/jrsssb/qkad023`. The other DOI-bearing entries checked against
   Crossref matched their cited volumes, years, article numbers, and page
   spans.
6. Aligned the unfilled author disclosure form with the submission checklist:
   it now explicitly prompts for AI-assisted mathematical proof drafting
   and checking as well as generative editorial use, without inventing an
   author-approved statement.
7. Clarified the appendix's excluded `sup_{n>=0}` convergence claim: it
   already fails at time zero because the selected initial law tends to
   `nu_g`, not the fixed-point atom. The valid statement has a deterministic
   burn-in and is given by the post-entrance corollary.
8. Distinguished the ambient residual law's broad definition (valid for
   continuous profiles) from the extra map-side hypotheses needed for its
   global selection limit. This matches the appendix's bounded-continuous-
   profile finite-noise estimates.

Earlier 2026-09-27 targeted repairs to the sub-noise first-crossing proof,
scalar sharpness example, and keyword metadata are recorded in
`QTDS_V7_DYNAMICAL_PROOF_AUDIT.md` and the submission checklist.

## Still external or author-only

The three closest cited QTDS papers (Yang--Deng, Rabiee--Ghane--Zaj, Mohr)
remain subscription-preview-only in the checked public routes; OpenAlex,
Semantic Scholar, and exact-title arXiv queries supplied no legal public
full-text copy. `QTDS_LITERATURE_SCREEN.md` records the access checks. A
theorem-level priority comparison needs the articles' full text or a reader
with institutional access. The author has not yet supplied final metadata or
declarations; leave `../submission/AUTHOR_METADATA_AND_DECLARATIONS_FORM.md`
and title-page placeholders unfilled until author confirmation. Independent
human proof review and approval of the exact final upload remain open.

The bibliography's Minea--Păltănea journal URL did not respond over either
HTTP or HTTPS in the 2026-09-27 check. This is an access observation, not
proof that the cited paper or URL is invalid; its non-DOI bibliographic
details should be checked from a journal copy or reliable library record
before final upload.
