# QTDS journal-fit and compliance audit

**Checked:** 2026-09-26  
**Official journal page:** <https://link.springer.com/journal/12346>  
**Official aims and scope:** <https://link.springer.com/journal/12346/aims-and-scope>  
**Official submission guidelines:** <https://link.springer.com/journal/12346/submission-guidelines>

## V7 internal update (2026-09-26)

The current 31-page source adds a supercritical **two-parity path-space**
limit on each positive rescaled-time interval, strengthening the v6
one-time diagonal atoms, and a distinct sub-noise first-entrance law.
Their exact estimates and external-review questions are recorded in
`QTDS_V7_DYNAMICAL_PROOF_AUDIT.md`. A first-three-page regime map
distinguishes fixed-time, finite parabolic-time, and supercritical
normalizations. A subsequent presentation pass moved the complete
secondary basin-entry proofs to Appendix A, bringing the global
selection, finite-window path, and supercritical path theorem openings
to pages 9, 11, and 13. The current abstract is 203 words by `detex` and there
are six keywords and nine cited references. These are internal checks,
not independent mathematical review. The author-only declarations and
AI-use disclosure remain unfinished; the live guideline requirements
below are unchanged.

## V6 live recheck and dynamical fit (2026-09-26)

Both official pages were reopened successfully during the v6 revision.
The aims page says that related-area submissions need a **strong and
direct connection to finite-dimensional dynamical systems**. The current
paper now proves selected even/odd orbit convergence in
$C([0,T],\mathbb R^2)^2$ for every finite parabolic-time window and a
direct supercritical diagonal parity law; the Gaussian residual law
supplies initial states for these deterministic trajectories.
This is stronger than its earlier one-time pushforward positioning but
remains a result for one explicit skew-product family, not a general
normal-form or invariant-measure theory.

The live guidelines reiterate 150--250 abstract words, 4--6 keywords,
editable source files, a corresponding-author active email, relevant
Statements and Declarations, and a Data Availability Statement for
original research. They say missing declarations can make a submission
incomplete. The LLM wording exempts only AI-assisted copy editing; it
explicitly excludes generative editorial work and autonomous content
creation from that exemption. The present workflow includes mathematical
proof drafting and manuscript content generation, so the authors must
review the work and approve an accurate disclosure in a suitable
manuscript location rather than claiming the copy-editing exemption.
These author-only fields remain unfilled.

## Editorial fit

QTDS describes itself as a peer-reviewed journal for the theory and
applications of discrete and continuous dynamical systems.  Its official
aims-and-scope page adds an important desk-screening condition: a submission
centred on a related area must demonstrate a **strong and direct connection to
finite-dimensional dynamical systems**.  The present manuscript meets that
condition through the exact one-step hitting layer of a fixed point of the
explicit two-dimensional discrete skew-product map
\(F_g(x,y)=(y g(x),y(y-1))\), the selected-law whole-path parabolic-flow
limit, and the direct supercritical two-parity orbit-process law. Its exact
basin, sharp parity limits, finite-scale crossover, and two shrinking-target
first-passage law supply the deterministic mechanism and consequences. The title,
opening paragraphs, theorem section, and cover letter make that connection
explicit.  The result remains specific to this map and bounded-profile
subclass; no general attractor theory is claimed.

The official overview also explicitly says that numerical results are not of
interest unless they illustrate previously proved theoretical results.  This
manuscript is a theoretical result for the same explicit discrete skew-product
map, so it should remain proof-led and should not add numerical material merely
to imitate a journal convention.

The journal's own search restricted to QTDS returns 26 articles for “skew
product”, including work on induced dynamics from skew products and on skew
products with invariant multigraphs.  This supports the use of the
skew-product and fixed-point-preimage language in the title, abstract,
introduction, theorem presentation, and cover letter.  It does **not** support
claiming results on invariant graphs, entropy, or attractors.  The present
long-time theorem concerns scaled orbits in an exact basin, not those
invariant objects.

A focused screen of five QTDS articles, extended by a sixth degenerate-fixed-point
comparator in the v6 update, is recorded in
`QTDS_LITERATURE_SCREEN.md`.  It retains one exact in-text comparator and
one selection-theory contrast, while rejecting the remaining superficially
similar but mathematically inapt citations.  This
is intentional: QTDS's requirement that references be relevant is better
served by a short, defensible comparison than by journal-local citation
padding.

## Reviewer-risk framing implemented

**Round-4 dynamical-scope repair (2026-09-26):** the manuscript now states
the dynamical contribution as a selected-law result: a globally normalized
law on the noncompact hitting layer concentrates on the basin of a
nonhyperbolic fixed point and admits an explicit finite entrance estimate for
each prescribed target rectangle.  This is deliberately separated from the
formal pushforward identity and from any global-attractor or random-kernel
claim.

**Independent dynamical strengthening (2026-09-26):** a new proposition proves
uniform \(O(n^{-1/2})\) convergence on each explicit controlled rectangle,
simultaneously for all initial points in that rectangle.  Combined with the
selected-law mass estimate, its corollary gives a deterministic burn-in after
which every later iterate lies in a prescribed neighbourhood with the same
high-probability bound.  This remains a selected-initial-law statement and is
explicitly separated from uniform-in-time bounded--Lipschitz convergence.

The current source now makes this transfer quantitative on compact base
substrips: the eventual entrance-time tail is bounded by
\(C_M\varepsilon^{-1}\exp(-b_\alpha^2/(2\varepsilon^2))\), and the
post-entrance bounded-Lipschitz error is the sum of an explicit
\(O((n-T_\alpha)^{-1/2})\) orbit term and twice the same boundary-layer
error.  The entrance-time event is written as a countable intersection of
inverse images, so its measurability is part of the proof.  That older
coarse estimate does not by itself yield the separate v5 joint limit.

**Sharp parabolic extension (2026-09-26):** the new orbit theorem proves
\(n y_n^2\to1/2\) and explicit opposite even/odd vector limits on the
bounded-profile basin outside a countable finite-capture set.  The selected
initial law, conditioned on that basin, has two atomic scaled-orbit limits
at fixed positive noise.  The small-noise weights approach one half each
by a direct half-tube Gaussian rescaling.  The two orders of the time and
noise limits differ; that v4 theorem itself asserted no joint limit.
The v5 crossover theorem now supplies one for finite (\tau\).
The proof dependencies
and external-reader gate are recorded in
`QTDS_PARABOLIC_PROOF_AUDIT.md`.

For the globally bounded admissible subclass, the strengthening is global in
the fibre coordinate: the basin is exactly R x (-1,2), its selected-law mass
has the displayed finite-noise tail control, and the post-burn-in event is
stated as a countable intersection over all later times.  The result is still
not claimed for unbounded profiles or for a random/invariant dynamical system.
The two explicit profiles used in the paper are globally bounded
(‖g_a‖_∞≤5/4 and ‖g_*‖_∞≤1), so this subclass theorem applies to both
illustrative examples.  The uniform post-entrance constant is displayed
explicitly in the proof.
The bounded-profile dynamics is now stronger than a strip inclusion: the
fixed-point basin is exactly R x (-1,2), and a direct Gaussian density bound
gives an explicit finite-noise estimate for the mass outside that basin.
The compact-base entry proposition further gives an explicit
\(\eps^{-1}e^{-b_\alpha^2/(2\eps^2)}\) bound for failure of a uniform finite
entry event, followed by the profile-uniform local rate.  This is a fixed-time
selected-law estimate and does not by itself introduce a joint noise-time
limit; the new crossover theorem is separate.
The uniform orbit estimates use the Euclidean norm explicitly.  The audit also
records that bounded-profile forward dynamics has no fibre escape, whereas
noncompactness remains essential to the Gaussian sheet/root tail assembly.
A further deterministic proposition makes the exact basin and the local rate
uniform over every profile family bounded by a common (M); it expressly does
not upgrade the Gaussian selected-law limit to uniformity in the profile.  Its
actual assumptions are only continuity and the common sup-norm bound; the
main map-side hypotheses enter only when the selected-law theorem is applied
to an individual member.

The exterior-gap hypothesis is now accompanied by a directly checkable
sufficient subclass, (g(x)=a(x)\sin x) with (0<m\le a\le M), for which
(eta=m\sin\rho) works away from (pi\mathbb Z).  The theorem remains a
uniformly controlled class result, not a universal theorem for noncompact
fibres.  The Gaussian weighting is described as posterior-style residual
weighting; no prior universality or separate observation model is asserted.

The canonical source was refocused on 2026-09-24 without changing any
analytic hypothesis, estimate, example, or citation.  The title, abstract,
first two sections, theorem lead-in, related-work discussion, and cover-letter
template now foreground the same sequence: the base map $p(y)=y(y-1)$ has two
one-step preimages of its fixed point; their lifts give the exact
mixed-codimension hitting layer of the skew-product map; the Gaussian
perturbation compares those dynamically defined branches globally; and the
recorded direct corollary advances the selected law through every fixed
deterministic time.
`map-side hypotheses` replaces the potentially opaque `F-side hypotheses`.
The scalar escaping construction is explicitly framed as a sharpness
calibration rather than as an additional skew-product model.

**Follow-up source repair (2026-09-24):** all displayed equations now use a
single automatic, labelled sequence (the current PDF runs consecutively from
(1) to (11)); no manual `\tag` remains.  The theorem environments now have
independent counters, so proposition and remark numbering is consecutive
within type.  The related-work comparison now opens its section, before the
scalar sharpness calibration; the
main text and cover letter use `one-step inverse-geometric` rather than
`inverse-time` terminology.

**Reviewer-risk repair (2026-09-24):** the manuscript and cover letter now
identify the Gaussian object as an ambient selection law for deterministic
hitting geometry, whose fixed-time pushforwards are treated by the recorded
corollary.  The introduction identifies the global contribution as
physical allocation, derived countable-family packing, two tail controls, and
common-normalizer assembly, rather than a local codimension heuristic.  The
nonperiodic example is accurately described as a nonperiodic profile with
lattice roots, the inherited `C^3` class is not advertised as regularity
minimal, and the scalar construction is labelled as an auxiliary calibration
rather than a second dynamical model.  The source now distinguishes a finite
root-indexed family from a countably infinite one, as required by the theorem,
and follows the no-supplement path: no unfrozen Lean, formal-verification,
companion-proof-file, or reproducibility claim remains in the submission
manuscript.  The issue-by-issue closure record is
`QTDS_REVIEWER_RESPONSE_MATRIX.md`.

**Noncompactness and proof-completeness repair (2026-09-24):** the abstract
and introduction now identify the two distinct global tails---the continuous
sheet tail and the discrete root-family tail---and the fixed compact
containment obtained by choosing their spatial cutoffs before the small-noise
limit.  The periodic-admissibility proof now works on the circle
\(\mathbb R/L\mathbb Z\), so that a zero represented at an endpoint and its
periodic translate cannot be omitted from the exterior-gap argument.  This is
a completion of the pre-cutoff proof of the existing lemma, not a new result.

**Final reviewer-risk presentation pass (2026-09-24):** the periodic lemma
now writes the equality between circle distance and distance to its periodic
lift, making the exterior-gap lift explicit.  The scalar sharpness
calibration was placed in Appendix A at that historical revision; it is
Appendix B after the later basin-entry relocation, so the main QTDS narrative remains the
skew-product theorem while retaining the full sharpness record.  The
inherited \(C^3\) discussion identifies the actual global proof inputs
without weakening the frozen theorem.  Descriptions of the isolated family
now consistently say “finite or countable.”

This revision adds the recorded direct finite-time pushforward corollary,
the local-stability proposition and rate, the uniform-in-time local-basin
persistence corollary, the asymptotic basin-capture corollary, and the
finite-entrance estimate for prescribed local rectangles, the compact-base
entry and Gaussian boundary-layer estimates, and the elementary
genuinely nonperiodic profile check.  It does not add a
second-paper theorem, a long-time attractor claim, or an
unverified formal supplement.  The later v4 parabolic theorem now goes
beyond this historical finite-time account: it proves a sharp long-time
orbit asymptotic and selected-law parity limits.  The remaining fit risk is
the model-specific scope and the need for independent mathematical reading.
The v6 manuscript now proves a direct supercritical diagonal limit for
every time sequence with \(N_\eps\eps^2\to\infty\), in addition to the
finite-window path law. It does not assert a random transition kernel or an
unconditional fixed-positive-noise long-time law.
The manuscript also records that the bounded-Lipschitz convergence is
qualitative under the current global hypotheses; the root-cell,
physical-complement, basin-boundary, and compact-base entry rates are the
quantitative estimates asserted.
The \(C^3\) condition is documented as a uniform class convention, while the
local stability and global selection estimates use the explicitly listed
profile conditions.  The Gaussian prior is treated as model-specific: another
tail would require a new sheet-tail and root-packing check.

## Source-level requirements checked

| Requirement from the QTDS guidelines | Current status |
| --- | --- |
| Concise, informative title | Present; it names the one-step object, selection question, and system class. |
| Direct finite-dimensional dynamical-systems connection | Pass: the explicit map \(\mathbb R^2\to\mathbb R^2\) has an exact noncompact basin, sharp parabolic parity asymptotics, a selected whole-path flow limit, and a direct supercritical two-parity path law. |
| Title-page author-footnote convention | Pass in the current sources: author and affiliation information is displayed without a footnote symbol, as required by the guideline. The corresponding email remains an author-completion gate. |
| Abstract of 150--250 words | Pass: 203 words by `detex` count for the v7 source on 2026-09-26. |
| Four to six indexing keywords | Pass: six keywords. |
| Appropriate MSC codes | Pass, verified against the [official MSC2020 database](https://mathscinet.ams.org/mathscinet/msc/msc2020.html) on 2026-09-24: `37C05` (dynamical systems involving smooth mappings and diffeomorphisms), `60B10` (convergence of probability measures), and `41A60` (asymptotic approximations and expansions). |
| At most three displayed heading levels | Pass: `section`, `subsection`, and one run-in `paragraph`. |
| Numeric square-bracket citations and numbered references | Pass: the compiled manuscript has nine consecutively numbered, in-text-cited entries and no uncited bibliography entry. The list contains only works with published bibliographic records; screened arXiv preprints are retained in the internal literature record, not cited in the submission source. |
| DOI presentation | Pass: every cited work with a DOI displays it as a full `https://doi.org/...` link; the remaining cited book and journal article have no DOI asserted in the source. |
| Figure presentation | Pass: the cited figure is a proof-oriented analytical schematic of the base-map preimages, evidence scales, finite-window flow, and separately scaled supercritical path pair. `Fig1.pdf` is a one-page vector PDF with embedded fonts; verify the final package again after author approval. |
| Dynamical scope wording | Pass: the manuscript identifies \(\mu_{g,\varepsilon}\) as a selected initial-state law and distinguishes its proved path and direct diagonal limits from random transition kernels, invariant-measure claims, fixed-positive-noise unconditional long-time laws, and uniform-in-\(n\) BL convergence. |
| Editable source files | Pending assembly of the final, author-approved upload package. |
| Corresponding-author active email | Pending author confirmation; no email may be fabricated. |
| Statements and Declarations | **Blocking author gate:** the guideline says submissions lacking relevant declarations can be returned incomplete. The final title-page/manuscript package must replace all placeholders with author-confirmed competing-interest and data-availability statements. |
| Author contributions | Pending author-provided information in the submission interface. |
| LLM-use disclosure | **Blocking author gate.** QTDS states that LLMs cannot be authors; AI-assisted copy editing is exempt, while other use must be documented when applicable. The recorded workflow includes proof drafting and generative manuscript editing, so the authors must review and approve an accurate disclosure rather than invoke the copy-editing exemption. |

## Non-negotiable scope boundary

All content changes must comply with `QTDS_SUBMISSION_SCOPE.md`: use only
results available on or before 2026-08-24, do not add results intended for the
second paper, and do not modify the separately managed Lean workstream.

## Next editorial gates

1. Keep the literature screen current if the title, scope, or comparison
   paragraph changes; cite an additional work only if it makes a specific,
   accurate comparison.
2. Preserve the first-page and cover-letter answer to the editor's
   desk-screening question---*what discrete map, which preimage geometry,
   what selection law, and why is global control essential?*---after every
   later content edit.
3. Obtain an independent author-side mathematical read of the final PDF;
   language and static source checks cannot substitute for this review.
4. Obtain the missing author-confirmed metadata and declarations, including a
   data-availability statement, then run a final official-guideline check
   immediately before upload.
