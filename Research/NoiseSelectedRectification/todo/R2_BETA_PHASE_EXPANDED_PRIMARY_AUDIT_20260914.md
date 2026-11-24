# R2 beta escape package: expanded primary-source audit

Status: **priority_unverified.**  This is a theorem-level comparison audit of
the literal proved scalar calculation and two proof-completion candidates
listed below. It is deliberately not a
claim of priority, a claim that the searched literature is exhaustive, or a
general theorem for noncompact zero fibres.

## Package being tested

All three results begin with independent standard Gaussians `(X,Y)` and a
soft Gaussian likelihood.  The normal coordinate `Y` can be integrated out
exactly.  The package is:

| label | exact coefficient | current mathematical status | proof record |
| --- | --- | --- | --- |
| literal | `a_beta(x)=exp(-beta x^2)` | evidence has the `beta<1/2`, `beta=1/2`, and `beta>1/2` powers, including the critical `epsilon sqrt(log(1/epsilon))` and the supercritical `epsilon^(1/(2 beta))/sqrt(log(1/epsilon))`; the tilted `X` laws have the stated TV limits | `R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md`, `R2_NONCOMPACT_BETA_PHASE_SCALED_LAW_EVIDENCE_20260914.md` |
| finite-tail | `a(x)=exp(-beta x^2+q(x))`, with finite one-sided limits of `q` | critical and supercritical transformed-density/TV repairs passed after independent audits | `R2_FINITE_TAIL_CRITICAL_TV_REPAIR_20260914.md`; `R2_FINITE_TAIL_SUPERCRITICAL_TV_REPAIR_20260914.md`; `R2_FINITE_TAIL_SUPERCRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md`; `R2_NONCOMPACT_PHASE_ROBUST_EXTENSION_20260914.md` |
| critical log-tail | `a_alpha(x)=exp(-x^2/2)(1+x^2)^alpha` | exact-family evidence and marginal-TV proof repair passed; no general-tail or priority claim | `R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`; `R2_BETA_LOG_TAIL_CRITICAL_PHASE_20260914.md` |

The common finite-point geometry is regular: the zero fibre is `y=0` and
`partial_y F=a(x)` never vanishes at a finite `x`.  The mechanism to be
compared is instead the loss of a *uniform* normal lower bound as `|x|` tends
to infinity.  In the literal critical case the mass fills
`|x|=O(sqrt(log(1/epsilon)))`; in the literal supercritical case it is centred
near `x^2=log(1/epsilon)/beta`.  The log-tail theorem additionally changes
the critical escape coordinate and can create a `log log` factor.

## Recovered primary texts and what they actually establish

### Temme 1983: checked, but a different finite standard family

N. M. Temme, *Uniform asymptotic expansions of Laplace integrals*,
Analysis 3 (1983), 221--249, DOI `10.1524/anly.1983.3.14.221`, was recovered
as CWI report TW 224/82.  Its SHA-256 and theorem-page transcription are in
`R4_COALESCING_CONTACT_PRIMARY_TEXT_RECOVERY_20260914.md`.  In particular,
Theorem 3.3 is on report p. 11.  The checked standard family is the
Gamma/Laplace endpoint/saddle problem, with a finite endpoint and a moving
**simple** saddle; its conclusion is a uniform large-parameter expansion.

This checks a real precedent for uniform transition expansions.  It does not
state an integral over a noncompact regular manifold whose transverse scale
tends to zero at infinity; it has no literal `a_beta`, finite-tail, or
regularly varying log-tail coefficient; and the checked theorem does not
state convergence in total variation of normalized probability laws.
Consequently it does not directly instantiate any row of the package.  This
is a comparison of the recovered theorem only, not evidence that a suitable
generalization is absent from Temme's other results.

### Maslov--Fedoryuk 1981: bibliographic page recovered, theorem text unread

V. P. Maslov and M. V. Fedoryuk, *Logarithmic asymptotic of the Laplace
integrals*, Mathematical Notes 30 (1981), 880--883, DOI
`10.1007/BF01140224`, has a live Springer landing page.  On 2026-09-14 its
HTML was saved at `/tmp/beta_audit_sources/maslov_fulltext.html` (227900
bytes).  The page confirms the title, authors, printed pages, and the
translation note (from *Matematicheskie Zametki* 30(5), 763--768), but its
article body is paywalled: the rendered HTML exposes bibliographic and
reference sections, not displayed hypotheses, an integral, or a theorem.
The publisher PDF request did not return an article PDF.

Therefore the title is relevant evidence that logarithmic Laplace asymptotics
are an established subject, but it supplies **no checked inclusion or
exclusion** for the literal escape, finite-tail perturbation, or log-tail
classification.  In particular, it is invalid to infer either compactness,
minimum-at-infinity assumptions, a `log log` term, or normalized-law content
from this title.

### Chebotarev 1983: no article text recovered

A. M. Chebotarev, *Formula for the second term of the logarithmic asymptotic
of Laplace integrals*, Mathematical Notes 34 (1983), 620--625, DOI
`10.1007/BF01141780`, was retried through the publisher endpoints.  The local
file `/tmp/beta_audit_sources/chebotarev_1983.pdf` has SHA-256
`13922f979b0ee26b4792726b500e36bc7b84872bb1c2e8cd3475ee5a3453ca94`, but
`file`/`pdfinfo` identify it as HTML rather than PDF; `pdftotext` fails before
any article page can be extracted.  A later landing/fulltext retry ended in a
TLS reset.  Thus no theorem number, hypotheses, displayed integral, or
remainder is recovered.

It remains a relevant bibliographic warning only.  It cannot be used to say
that the package is covered, nor to say that it is not covered.

### Watanabe 2001: published Theorems 1--2 recovered and read

S. Watanabe, *Algebraic Analysis for Nonidentifiable Learning Machines*,
Neural Computation 13 (2001), 899--933, DOI `10.1162/089976601300014402`, is
indexed by OpenAlex as `W2120217353`.  The 2026-09-14 record says the
published paper is closed access.  It lists two historical CiteSeerX
submitted-version identifiers (`10.1.1.182.5499` and `10.1.1.37.465`) with
the old `ncwata.pdf`/`ncwata.ps.gz` locations. A later archived CiteSeerX
recovery produced a readable May 2000 author manuscript for identifier
`10.1.1.37.465`; its Theorems 1--2 are compared in
`R7_WATANABE_2001_PRIMARY_TEXT_ACCESS_AUDIT_20260914.md`. Direct publisher
access to the published theorem pages was later resolved in
`R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`.

The author manuscript's displayed theorems concern iid expected free energy
under analytic learning assumptions and, in Theorem 2, a compactly supported
smooth prior. They do not state R7's deterministic noncompact Gaussian
evidence, exact tail family, escape coordinate, or TV law. This is a checked
non-inclusion for the author manuscript and the checked published Theorems
1--2, not a priority conclusion.

## Feature-by-feature decision matrix

| package feature | checked source result | justified decision |
| --- | --- | --- |
| finite `epsilon`-dependent escape caused by `a(x)->0` along a regular noncompact fibre | Temme's checked endpoint/saddle family is finite; Maslov--Fedoryuk and Chebotarev have compact-support hypotheses; the displayed Watanabe author theorems concern iid expected free energy | no checked theorem directly covers the feature |
| literal three-phase threshold `beta=1/2` with exact constants | no checked theorem states this model | priority unresolved |
| finite nonzero tail limits of `q` and asymmetric escape weights | no checked theorem states this perturbation | priority unresolved |
| regularly varying critical factor `(1+x^2)^alpha`, especially the `alpha=1/2` `epsilon log log(1/epsilon)` boundary | only titles identify logarithmic-asymptotic literature; no theorem text says this | priority unresolved; the `log log` factor is not a novelty claim |
| normalized marginal TV limits and their explicit escape coordinates | Temme's checked theorem is an integral expansion and does not state these; the remaining sources are unread | no direct comparator recovered |
| broad claim that uniform Laplace analysis is new | Temme provides checked prior uniform-asymptotic work | ruled out |

## Required next source gate

## Subsequent normalized-law comparator update (2026-09-14)

`R7_NONCOMPACT_NORMALIZED_LAPLACE_COMPARATOR_20260914.md` now records a
readable primary theorem-level comparison to Schillings--Sprungk--Wacker
(2020), Assumptions 1--2 and Theorem 2, pp. 920--925. That theorem establishes
single-Gaussian Hellinger convergence under a unique minimizer and
positive-definite Hessian. The exact R7 family has the noncompact zero fibre
`{y=0}`, tangent flatness, and normal Hessian tending to zero at infinity, so
it cannot instantiate that theorem. This is a checked non-inclusion for one
normalized-law comparator. It neither resolves the Watanabe journal-version
comparison nor establishes priority; the package remains `priority_unverified`.

The package must remain `priority_unverified` until a readable primary source
is obtained for the closest logarithmic/minimum-at-infinity line and compared
at the level of its exact integral, domain, assumptions, and conclusion.  A
valid release gate must decide all of the following separately:

1. Does the source allow a noncompact domain or a compactification with the
   leading region escaping to its boundary as the noise decreases?
2. Does it allow a nonvanishing finite-point normal derivative whose infimum
   is zero only at infinity?
3. Does it cover an amplitude with finite unequal tail limits or the
   regularly varying `(1+x^2)^alpha` tail?
4. Does it prove a normalized-measure conclusion, and in which topology?

Until then, the correct research statement is limited to the proved explicit
Gaussian models.  None of the source attempts above supports “first”, “new
minimum-at-infinity theorem”, “new log correction”, or “submission ready”.

## Recovery disposition (2026-09-14)

`R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md` supersedes the prior
access-only entries for Maslov--Fedoryuk (1981) and Chebotarev (1983). It
records Math-Net primary scans, hashes, page locators, and displayed-theorem
transcriptions. Both checked theorems impose compact support and yield only
unnormalized logarithmic asymptotics; they do not instantiate R7's noncompact
escaping mass, exact `log log` normalization, or marginal total-variation
law. This is checked non-inclusion of those displayed theorems, not a search
exhaustion or priority conclusion. The May 2000 Watanabe author manuscript and
published Theorems 1--2 are now checked non-inclusion at their displayed
scopes; the package remains
`priority_unverified`.
