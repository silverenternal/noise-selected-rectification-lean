# R2 noncompact beta-phase: primary-source audit

Status: **priority unverified; not a novelty claim and not a paper lead until
this audit is completed with accessible theorem text.**  This document tests
the exact result in `R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md` against
the closest primary literature.  Bibliographic discovery, an abstract, or a
title containing "logarithmic" is not treated as a theorem-level exclusion.

## Exact object being audited

For independent standard normals `(X,Y)`, put

```text
F_beta(x,y) = exp(-beta x^2)y,                 beta > 0,
Z_beta(epsilon) = E exp(-F_beta(X,Y)^2/(2 epsilon^2)).
```

The exact Gaussian integration reduces this to

```text
Z_beta(epsilon) = integral phi(x)
  / sqrt(1 + epsilon^(-2) exp(-2 beta x^2)) dx.             (1)
```

The conventional proof already recorded in the evidence file gives all three
constants:

```text
0 < beta < 1/2:  Z_beta(eps) ~ eps / sqrt(1-2 beta),
beta = 1/2:      Z_beta(eps) ~ 2 eps sqrt(log(1/eps))/sqrt(pi),
beta > 1/2:      Z_beta(eps) ~ C_beta eps^(1/(2 beta))/sqrt(log(1/eps)).
```

The distinction from an ordinary fixed compact Morse--Bott calculation is
material.  The zero set is the regular noncompact line `y=0`, while its normal
derivative `exp(-beta x^2)` tends to zero at infinity.  At and above the
threshold, leading mass is supported on an `epsilon`-dependent, escaping
region. The normalized-law theorem is now proved for the literal model in
`R2_NONCOMPACT_BETA_PHASE_SCALED_LAW_EVIDENCE_20260914.md`: at criticality
`X/sqrt(2 log(1/eps))` converges in total variation to the uniform law on
`[-1,1]`; above it, the sign and centred square
`X^2-log(1/eps)/beta` have the stated explicit limiting law. These remain
model-specific analytic statements, not priority claims or a general theorem.

## Recovered and checked sources

| Source | Primary locator and recovered fact | Comparison with (1) | Decision |
| --- | --- | --- | --- |
| V. P. Maslov and M. V. Fedoryuk, *Logarithmic asymptotic of the Laplace integrals*, Mathematical Notes 30 (1981), 880--883, DOI [10.1007/BF01140224](https://doi.org/10.1007/BF01140224) | Crossref's publisher record supplies the authors, journal, volume, issue 5, and pages 880--883. Its publisher text-mining link is `http://link.springer.com/content/pdf/10.1007/BF01140224.pdf`. The accessible request on 2026-09-14 returned a publisher interstitial/TLS failure rather than the article PDF, so no formula or theorem number has been read. | The title is a strong warning that logarithmic factors in Laplace asymptotics are classical. It does **not** establish that its hypotheses include a noncompact regular zero set with a normal scale vanishing at infinity, the soft likelihood in (1), or the three beta regimes. | Relevant but theorem scope **unread**. It prevents a novelty inference from the critical log alone; it neither subsumes nor clears the candidate. |
| A. M. Chebotarev, *Formula for the second term of the logarithmic asymptotic of Laplace integrals*, Mathematical Notes 34 (1983), 620--625, DOI [10.1007/BF01141780](https://doi.org/10.1007/BF01141780) | Crossref's publisher record supplies author, volume, issue 2, and pages 620--625, with the primary PDF endpoint `http://link.springer.com/content/pdf/10.1007/BF01141780.pdf`. That endpoint returned an HTML bot/interstitial response, not article text. | Again confirms an established logarithmic-Laplace research line. No theorem body was recovered, hence no assertion about noncompactness, escaping saddles, constants, or probability laws is licensed. | Relevant but theorem scope **unread**. |
| S. Watanabe, *Algebraic Analysis for Nonidentifiable Learning Machines*, Neural Computation 13 (2001), 899--933, DOI [10.1162/089976601300014402](https://doi.org/10.1162/089976601300014402) | An archived CiteSeerX May 2000 author manuscript and the published Theorems 1--2 (printed pp. 903--904) are recovered and read; see `R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`. They concern iid expected free energy and a compactly supported smooth prior in Theorem 2. | The beta model is smooth at every finite point, has no finite singular parameter, and its critical region escapes to infinity. The checked theorems state neither this deterministic Gaussian evidence nor an escaping TV law. | Checked non-inclusion for the displayed author and published Theorems 1--2 only; do not infer priority. |
| N. M. Temme, *Uniform asymptotic expansions of Laplace integrals*, Analysis 3 (1983), 221--249, DOI [10.1524/anly.1983.3.14.221](https://doi.org/10.1524/anly.1983.3.14.221) | Primary text was recovered separately in `R4_COALESCING_CONTACT_PRIMARY_TEXT_RECOVERY_20260914.md`: CWI report TW 224/82, Theorem 3.3 at report p. 11. It treats a Gamma/Laplace standard family, uniformly in endpoint/saddle parameter. | It supplies a real uniform-asymptotic precedent, but its recovered standard family has a finite endpoint and a simple moving saddle. It does not state (1), an escaping Gaussian normal scale, or a normalized posterior law. | Does not subsume the audited statement on checked text; it makes any claim that uniform asymptotics themselves are novel untenable. |

The two Springer articles are recorded despite inaccessible theorem text because
they are the closest direct primary warning found in this pass.  They are not
used to manufacture a priority conclusion.  SHA-256 cannot honestly be given
for either article because no article PDF was recovered.

## What is classical already, and what would need proof

## Subsequent R7 normalized-law comparison (2026-09-14)

The exact logarithmic-tail subfamily has one additional readable normalized-law
comparator in `R7_NONCOMPACT_NORMALIZED_LAPLACE_COMPARATOR_20260914.md`:
Schillings--Sprungk--Wacker (2020), Assumptions 1--2 and Theorem 2,
pp. 920--925. Its unique minimizer and positive-definite Hessian assumptions
fail for R7's noncompact minimizer line and degenerating normal Hessian.
Accordingly its single-Gaussian Hellinger conclusion does not subsume R7's
escaping TV limits. This theorem-level non-inclusion is limited to R7; it
does not clear the literal beta model or prove firstness for either model.

| Proposed feature | Audit result | Consequence for a seven-day paper |
| --- | --- | --- |
| Exact integration of the Gaussian normal coordinate | Elementary Gaussian completion; fully derived in the local evidence file | Cannot carry novelty. |
| A log correction in a Laplace-type integral | Directly adjacent primary literature exists (Maslov--Fedoryuk and Chebotarev) | A paper cannot advertise the critical `sqrt(log)` factor alone as new. |
| Uniform/transition asymptotics | Temme gives a classical uniform-asymptotic precedent | Novelty must be tied to the specific nonproper mechanism or to a new theorem, not to uniformity as a label. |
| The three-regime phase diagram for the literal `F_beta` model, including constants | No retrieved theorem text has been shown to state this exact model or all three laws | **Unresolved**, not evidence of firstness. |
| Critical and supercritical normalized-law limits | The literal-model marginal-TV proof is complete, but no retrieved checked theorem states these physical probability-law limits | A potentially stronger comparison target; it still requires dedicated theorem-level source comparison. |
| General nonproper theorem | No theorem is currently formulated or proved | Must not appear in title, abstract, or novelty language. |

## Required priority gate before any manuscript claim

1. Completed for Maslov--Fedoryuk 1981 and Chebotarev 1983:
   `R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md` records their displayed
   integrals, hypotheses, pages, and compact-support non-inclusion. Extend
   this theorem-level screen to further minimum-at-infinity comparators.
2. Extract the exact theorem and compactness/analyticity hypotheses from
   Watanabe 2001 (or a directly relevant primary singular-learning paper).
   Compare its integration domain and its singular locus with `y=0` and the
   escaping region `|x|` of order `sqrt(log(1/eps))`.
3. Compare the already-proved literal normalized-law theorem in
   `R2_NONCOMPACT_BETA_PHASE_SCALED_LAW_EVIDENCE_20260914.md` against primary
   sources in an explicitly named topology. The exact log-tail family now has
   its transition-mass and pushforward-density repairs and independent audit;
   the finite-tail supercritical extension has passed its independent
   adversarial proof audit.
4. Search source text specifically for the phrases/concepts "minimum at
   infinity", "noncompact Laplace integral", "loss of normal hyperbolicity",
   and ``escaping saddle''.  Add every source that actually yields a theorem
   comparison, including adverse ones.

## Honest decision

The literal beta calculation is a useful and rigorous model result: it shows
that pointwise regularity of a noncompact zero fibre does not force an
`epsilon` evidence law, and it identifies an exactly solvable escape
threshold.  The present source evidence is insufficient to call it a first
result, high-originality result, or Q2 submission lead.  Its status remains
**priority_unverified**. The literal normalized-law theorem is complete. The
exact critical log-tail family has since cleared its identified proof repairs
in `R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`; the finite-tail supercritical
extension has an independent proof audit. A valid future contribution requires
theorem-page exclusions for the resulting package and an independently
delimited extension beyond these explicit Gaussian models.

## Log-tail recovery disposition (2026-09-14)

For the exact logarithmic-tail family, the former unread status of
Maslov--Fedoryuk (1981) and Chebotarev (1983) is superseded by
`R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md`. The recovered primary pages
show compactly supported amplitude hypotheses and unnormalized logarithmic
integral conclusions; neither displayed theorem directly covers R7's
noncompact escaping mass, exact `log log` normalizer, or TV law. The May 2000
Watanabe author manuscript and published Theorems 1--2 are now read and
non-including at their displayed scopes. Hence this narrows checked comparators
without closing the priority gate.

`R7_WATANABE_2001_PRIMARY_TEXT_ACCESS_AUDIT_20260914.md` records the current
author-version and publisher access boundary with response hashes. It leaves
each theorem-level feature undecided, so the Watanabe row cannot be used for
either inclusion or non-inclusion.
