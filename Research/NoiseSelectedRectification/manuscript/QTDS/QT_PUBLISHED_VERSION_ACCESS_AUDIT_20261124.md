# Joannides–Le Gland: 2002 published-version access and verifiable comparison

Date: 2026-11-24. This is a model-assisted source and access audit, not an independent human review, a complete theorem comparison, or a priority determination.

## Source identities and access

- The publisher's [article landing page](https://link.springer.com/article/10.1023/A:1013737907166) identifies Marc Joannides and François Le Gland, *Small Noise Asymptotics of the Bayesian Estimator in Nonidentifiable Models*, *Statistical Inference for Stochastic Processes* 5 (2002), 95–130. It supplies an abstract and 19 references, and describes its material as a preview of subscription content.
- On this machine, a request to the publisher's `/content/pdf/10.1023/A:1013737907166.pdf` returned HTTP 200 only **after redirecting to the article HTML landing page**; the response was HTML, not a PDF or the published full text. Status code alone is therefore not evidence that the paper was obtained.
- OpenAlex's DOI work record identified its available HAL copy as `submittedVersion`, with source `[Research Report] RR-3675, INRIA. 1999`, and separately described the DOI location as `publishedVersion` with no PDF URL and not open access. Semantic Scholar likewise pointed to the HAL report. These indexes are discovery aids; their assertions do not independently establish the content of either version.
- The [1999 author report RR-3675](https://inria.hal.science/inria-00072997/file/RR-3675.pdf) was previously downloaded as `reference-evidence/Joannides_LeGland_INRIA_RR3675_1999.pdf`, SHA-256 `19923b905eace52d33b3d27c4ee83efc7c27e187941dd0f4cc8c6261df6f3471`. It has 30 PDF pages including the repository cover and back matter; the original report's title page says 24 pages. An institutional subscription or other authorized published copy is still needed for reading the journal text.

## Directly verifiable comparison

The publisher's public abstract was compared against the visually rendered original report title/abstract page (PDF page 4). The English abstract has the same wording apart from line breaking and typography. Both describe a deterministic signal observed in Gaussian white noise, a minimum set that is a submanifold, posterior concentration, an explicit limit and a convergence-rate study. This independently confirms that the *published abstract* already frames the minimum set as a submanifold; it does **not** establish which precise hypotheses the journal's theorems impose.

The 19 references in the publisher's public list were compared by author and cited work, in order, against printed p. 13 / PDF p. 18 of the report. They correspond item-for-item in the same order; there are formatting and punctuation differences. In particular both lists include the Ellis–Rosen manifold and isolated-minimum papers and Hwang's weak-convergence paper. Matching abstract and bibliography support the identification of closely related versions; they do **not** prove the statements, proofs, theorem numbering, or intervening wording are identical. Different 24- and 36-page counts alone do not establish a substantive difference, since layout may differ.

## Scope of the unresolved theorem comparison

The contents of the 1999 report, including its displayed A–E assumptions, mixed-dimension discussion, posterior and normal-coordinate limits and noncompact example, were audited in `QT_PRIOR_ART_RECOVERY_20261124.md` and `QT_REPORT_IMPLICATION_20261124.md`. Those report-specific observations must not be passed off as observations of the unavailable published theorem statements. In particular, the abstract's reference to a submanifold does not answer whether the 2002 article requires a neighborhood constant-rank condition, a tangent/kernel condition, or another geometrical assumption in its theorem hypotheses; nor does it settle the report's rank-wording question.

Once a legally accessible 2002 copy is available, compare the **actual text** of its setup, rank/manifold hypotheses, stated posterior convergence mode, normal displacement result, mixed-dimensional discussion, and noncompact example against the corresponding report sections. Record page and theorem numbers of both versions and any exact differences. Until then, report the present limitation, avoid assertions about the published theorem's correctness, and do not assert that the report and published proofs are identical.

## 2026-11-25 follow-up discovery

The [RePEc/IDEAS record](https://ideas.repec.org/a/spr/sistpr/v5y2002i1p95-130.html) labels the publisher full text subscription-restricted and offers a LibKey library-access link. This is a potential institutional access route for the coordinating author, not evidence of an available subscription or successful retrieval. A direct LibKey attempt through the browsing tool was inaccessible; the published article text remains unverified and the theorem-level comparison above remains open.
