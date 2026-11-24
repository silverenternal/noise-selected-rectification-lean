# Applied Mathematics and Computation (AMC): submission-preparation checklist

**Scope:** Current working candidate for the second-stage periodic-profile paper only. This is a preparation aid, not a final journal-selection or submission approval. Manuscript/status reconciliation: 8 October 2026 (GMT+8). The fresh Guide-for-Authors fetch on 8 October was CAPTCHA-blocked; general instructions below reflect the prior accessible official-guide review and must be rechecked in the submission portal. Elsevier's official June 2026 author factsheet on generative-AI disclosure was separately retrieved and reviewed; it says to declare AI use in manuscript preparation immediately before the references, with an exception only for basic spelling/grammar/punctuation checks and accessibility-only assistive technology.

## 1. Candidate status and fit

- **Working candidate:** *Applied Mathematics and Computation* (Elsevier).
- **Journal classification is not certified:** the current publisher metrics panel displays Impact Factor 3.2. Clarivate's 17 June 2026 announcement says JCR 2026 reflects 2025 data, which resolves the edition/data-year convention for that release; the panel itself still does not label its metric year. The exact authorized 2025 upgraded CAS Mathematics-major Zone 2 row has not been obtained. Keep AMC provisional until that row is verified from the authorized table.
- **Scope risk:** AMC describes an applied-mathematics/computational-numerics scope. The manuscript is principally theorem-and-proof driven, although it calculates two nonlinear periodic examples and discusses a degenerate example. A recent close topical precedent is López, Pagola and Palacios (2024), on Laplace asymptotics; that helps topical proximity but does not establish acceptance fit or make the present paper computational in emphasis.
- **Do not call the selected paper AMC's objectively “best” paper.** It is a relevant, open-access published example chosen as a technical/style reference.

## 2. Official guidance and reference links

- [AMC Guide for Authors](https://www.sciencedirect.com/journal/applied-mathematics-and-computation/publish/guide-for-authors)
- [Elsevier official AI-policy factsheet for journal authors (June 2026 PDF)](https://researcheracademy.elsevier.com/uploads/2026-06/genai_factsheet_authors_v1_updated-1.pdf)
- [Elsevier Generative AI policies for journal authors](https://www.elsevier.com/about/policies-and-standards/generative-ai-policies-for-journals)
- [Elsevier LaTeX instructions](https://www.elsevier.com/researcher/author/policies-and-guidelines/latex-instructions)
- Official journal-linked CAS LaTeX bundle: [els-cas-templates.zip](https://assets.ctfassets.net/o78em1y1w4i4/5uFmLZJTPDMAUjFnHRpjj8/6f19a979146eb93263763d87a894ab0d/els-cas-templates.zip)
- Official general Elsevier bundle: [elsarticle.zip](https://assets.ctfassets.net/o78em1y1w4i4/4MpsJHO0MOJ2xZuwGTAbOZ/7bc64af36477c5d6cfce335a1f872363/elsarticle.zip)
- Topical published reference: [López, Pagola & Palacios (2024), DOI 10.1016/j.amc.2024.128987](https://doi.org/10.1016/j.amc.2024.128987). Repository record identifies the OA published version and exposes the [direct PDF download](https://academica-e.unavarra.es/bitstreams/117c5310-7fcf-4bfc-a16c-f1179a79023b/download).

The journal-linked CAS package contains `cas-sc` and `cas-dc` classes, sample manuscripts, bibliography style and documentation. Elsevier's general `elsarticle` package contains numbered and author-year samples/styles. The AMC guide encourages a LaTeX template; it does not make either class mandatory. Prefer the AMC-linked CAS package when adapting the manuscript, and re-check the submission portal's file instructions at submission. Do not submit only a PDF when source files are requested.

## 3. First-submission requirements

### Manuscript and front matter

- [ ] **Editable source required:** submit LaTeX source and all included `.tex`, bibliography, figure, and non-standard style/class assets as applicable; PDF alone is not source. Word submissions must be single-column; LaTeX may be double-column.
- [ ] **Title-page metadata:** title, complete author list in the submission-system order, affiliations with country, corresponding-author email, and applicable present/permanent-address notes. Do not invent these fields; obtain them from the authors.
- [ ] **Review model:** single-anonymized. The guide does not call for a blinded manuscript or a separate title-page file.
- [ ] **Abstract:** factual and no more than **250 words**; should stand alone and avoid references and unexplained abbreviations.
- [ ] **Keywords:** **1–7 English keywords**.
- [ ] **References:** numbered square-bracket citations in first-appearance order; ensure one-to-one citation/list coverage and use LTWA journal-title abbreviations. Include DOI where available. Give access dates for web references as the guide directs.

### Required statements and accompanying files

- [ ] **Data availability statement:** required at submission. Deposit and cite/link research data where applicable; if sharing is not possible or no shareable data were generated, state the accurate reason/status. Decide explicitly how the Lean formalization/source artifacts are to be treated; do not describe them as deposited or archived unless there is a persistent, accessible link.
- [ ] **Funding:** disclose funding and sponsor roles in study design, data collection, analysis, interpretation, writing, and the submission decision; state no funding if that is true.
- [ ] **Competing interests:** every author completes Elsevier's declarations tool. Upload its generated Word declaration file; signatures are not required.
- [ ] **Generative-AI disclosure:** if generative AI or AI-assisted technology was used in manuscript preparation (outside the guide's stated spelling/grammar/reference-checking exceptions), add the prescribed statement before the references. Decide from the actual author workflow; do not assume either use or non-use.
- [ ] **Permissions:** obtain written permission and credit for any third-party copyrighted content where required.

### Figures, tables, supplements, and length

- [ ] Submit figures/artwork as separate files, cite and number them in order, and provide captions. Use suitable file formats/resolution; tables must be editable text rather than images.
- [ ] Supplementary material is optional/encouraged. If used, cite it in the manuscript and submit it with the initial submission with a concise caption.
- [ ] Highlights are **encouraged, not mandatory**: separate editable file, 3–5 bullets, each no more than 85 characters including spaces.
- [ ] More than **25 manuscript pages** triggers extra scrutiny; this is not stated as a hard page limit.
- [ ] The reviewed guide does not state a journal-specific mandatory cover letter or a routine standalone funding/AI form. Follow any additional portal prompts when submitting.

## 4. Current manuscript gap check

Reconciled against the current `manuscript/second_stage_periodic/main.tex`, its included sections, the latest numerical run, and the rebuilt PDF on 8 October 2026:

| Item | Current status | Action before submission |
|---|---|---|
| Source format | Editable LaTeX; `main.tex` inputs `profile_class_core.tex` and `periodic_core.tex`. It still uses generic `article`, not the journal-linked CAS class. The reviewed guide encourages a template but does not make that class mandatory. | Package every source/include/style asset. Adapt to `cas-sc`/`cas-dc` only if useful or requested by the live portal; perform a clean compile of the submission package. |
| Authors/affiliations | `\author{}` and `\date{}` remain empty. | Obtain author-approved names/order, affiliations and countries, corresponding-author email, and any address notes. |
| Abstract | Shortened to below the 250-word cap. A prose-only source count after stripping math is 196 words; counts that tokenize formula notation differ. | Preserve the bound, recount using the final submission workflow, and keep the abstract self-contained. |
| Keywords | Six English phrases are present. | Within the 1–7 range; check terminology and field-standard wording. |
| Citations/references | Manual `thebibliography`; citations use `\cite` and bibliography order follows first citation in the inspected main file. | Verify rendered square-bracket numbering, full citation coverage, LTWA abbreviations, DOI metadata and web-reference access dates after template conversion. |
| Data statement | Not found in the inspected manuscript. | Add a truthful statement and decide whether/how Lean source artifacts will be made citable/accessible. |
| Funding statement | Not found. | Obtain funding and sponsor-role details, or confirm a no-funding statement is accurate. |
| Competing interests | Not found in manuscript; no declarations-tool output is in this source folder. | Each author completes the declarations tool; attach its generated `.docx`. |
| AI statement | Not present. AI-assisted manuscript prose revision and organization occurred in this workflow; Elsevier's official June 2026 factsheet says AI use in manuscript preparation should be declared immediately before references, except basic spelling/grammar/punctuation checks and accessibility-only assistance. | Add a disclosure after the authors confirm tool/service name and scope of use and have reviewed/verified the AI-assisted content. Suggested Elsevier wording: `During the preparation of this work the author(s) used WorkBuddy AI (GPT-6 Luna) in order to help organize the manuscript and revise prose for clarity. After using this tool/service, the author(s) reviewed and edited the content as needed and take(s) full responsibility for the content of the publication.` Do not add the review/responsibility clause as fact until authors confirm it. |
| Figures/tables | A numerical results table is now in `main.tex`; it is editable TeX and renders legibly in the rebuilt PDF. No separate figure artwork is used. | Keep the table editable; no separate artwork file is needed unless new figures are added. |
| Highlights | No separate highlights file identified. | Optional; prepare 3–5 concise bullets if useful. |
| Length/build | Latest two-pass `pdflatex` build is 21 pages, below the >25-page extra-scrutiny threshold; no unresolved references/citations. Two nonfatal bibliography `Underfull \hbox` notices remain. | Rebuild after all metadata/statements/template decisions and inspect the final packaged PDF. The 25-page threshold is scrutiny guidance, not a hard cap. |
| Scope positioning | Direct numerical checks have been added, improving the fit, but the paper remains proof-led and the numerical section is a sanity check rather than a substantial computational method/application. AMC's official scope emphasizes computational work, algorithms, their analysis, and numerical results. | Treat scope fit as improved but still a real editorial risk. Do not invent an application; if AMC is retained, explain the computational contribution and reproducibility clearly. |
| Novelty / theorem contribution | Prior-art comparison is materially improved, but priority is explicitly unverified. No directly matching theorem was identified in the bounded screen; this does not prove none exists. The unconditional contribution remains specific to the periodic simple-root profile class and physical allocation. | Complete the remaining theorem-level noncompact clean-minimum/countable-tail screen, sharpen the transferable mathematical contribution, and retain conservative non-priority wording. |
| Lean verification | Main theorem/source crosswalk has been independently reviewed with no substantive mismatch reported; previous records document successful target/trusted-boundary checks. No fresh Lean build was run in the latest manuscript-rebuild pass. | Before submission, rerun the relevant theorem files and trusted-boundary/build checks at a recorded repository state; include reproducibility instructions/artifact access. |
| CAS/JIF gate | AMC remains provisional. Publisher page currently displays Impact Factor 3.2, which clears the numeric >3 threshold as displayed; the exact authorized 2025 upgraded CAS Mathematics-major row for print ISSN 0096-3003 has not been verified. | Obtain and preserve the authorized 2025 row (edition, ISSN mapping, major, zone). Reconfirm the JCR year/edition and current author instructions at submission. |
| Numerical evidence | Table values match separately preregistered run 002 in `runs/2026-10-08-run-002/`. At the two smallest epsilons, evidence-coefficient errors are 1.206%/0.599% (sine) and 0.903%/0.449% (perturbed sine); rare-mass errors are ≤0.204%. Earlier run 001 remains correctly logged as inconclusive. Order-64/96 stability is excellent, but is not a certified quadrature error bound; no larger-domain or independent arbitrary-precision pass was run. | Retain the full run provenance/config/code/results and describe as finite-range corroboration only, not proof. Consider an independent precision/domain check if numerical claims are central to the editorial fit. |

### Correct statement of the second-stage contribution (do not conflate with QTDS)

The active second-stage paper is **not** merely a pair of examples or a numerical appendix. Its central unconditional result is a class-level theorem for every stated `PeriodicSimpleRootProfile`: under the actual standard-Gaussian prior and one explicit physical allocation, the full evidence satisfies `E_g(ε)=L_g ε+A_g ε²+o(ε²)` with explicit positive coefficients. The proof closes the moving noncompact sheet's second-order remainder by odd first-variation cancellation, assembles countably many isolated-root contributions with a summable Gaussian majorant, and controls the complement by a profile-derived energy gap. The same allocation yields the true posterior rare-root-union rate `Π_ε(I)/ε→A_g/L_g` and fixed-root-box rates.

Further unconditional stage-two theorems (at the same stated profile-class and physical-allocation scope) include the explicit full-posterior sheet limit; conditional countable atomic limit on the physical root-box union; discrete root-label `ℓ¹` convergence; the sharp boundary that physical conditional laws remain maximally separated in probability total variation from atomic limits; a first posterior correction for a specified observable class; a tangential signed correction with a total-variation obstruction; and an exact ambient bounded-Lipschitz distance order `Θ(ε)`. The sine and `sin+sin³` examples instantiate the class theorem; the cubic-degenerate example proves failure of a uniform isolated-box `O(ε²)` scale, not a full-evidence expansion. The original canonical selected-cell result is separate and remains conditional on an unproved nonescape hypothesis.

This contribution inventory belongs to the **second-stage periodic-profile paper** and is cross-checked in `todo/N3_SECOND_STAGE_PERIODIC_MANUSCRIPT_MATH_AUDIT_20260927.md`. The prior QTDS-facing manuscript shares some model/setup background, but its dynamical orbit/crossover/entrance-time conclusions are not counted as stage-two results, and the stage-two coefficient/posterior-correction theorems are not imported from QTDS. This distinction is about manuscript scope, not a claim that every underlying definition is unrelated.

AMC scope fit remains a **separate editorial question**: the mathematical theorem package is substantive, while its added finite-range quadrature is corroborative and not itself a new computational method/application. Do not use the absence of a large computational method to describe or discount the mathematical contributions above.

## 5. Reference and template files in this folder

- `AMC_Official_CAS_LaTeX_Templates.zip` — downloaded from Elsevier's official CAS-template URL; archive inspection confirmed both single- and double-column classes and sample files.
- `Elsevier_elsarticle_Template.zip` — downloaded from Elsevier's official general LaTeX-template URL; archive inspection confirmed numbered and author-year samples/styles.
- `Lopez_Pagola_Palacios_2024_Laplace_Method.pdf` — **not present locally yet**. The repository host timed out on direct download from this environment. Use the direct PDF URL above; the repository page confirms open-access, published-version status. This article is a topic-specific reference, not a claim about an official journal “best paper” ranking.

## 6. Recommended order of work

1. Verify AMC's exact authorized 2025 CAS Mathematics-major classification row and the applicable IF/JCR year; if either criterion fails, re-screen journals before submission.
2. Obtain author/front-matter metadata and prepare truthful data availability, funding, competing-interest, and applicable AI statements; generate the declarations-tool file.
3. Finish the theorem-level novelty screen and decide whether the current proof-led paper is a defensible AMC scope fit; keep numerical results explicitly corroborative.
4. Package all LaTeX/Lean/numerical source artifacts and decide how to provide persistent access; rerun the relevant Lean/trusted-boundary checks at a recorded state.
5. Recheck live Guide-for-Authors/portal requirements, then rebuild the final package, review references and statements, and optionally prepare highlights.
