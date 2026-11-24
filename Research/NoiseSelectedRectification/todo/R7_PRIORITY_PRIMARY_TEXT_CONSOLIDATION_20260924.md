# R7 priority: primary-text consolidation (2026-09-24)

**Decision:** `priority_unverified`.  The present record is a bounded
consolidation of comparisons for which a readable primary theorem text and
page locator have been retained.  It decides neither firstness nor
non-firstness.  In particular, it does not infer a priority result from the
absence of a matching theorem in a finite screen, from a title or abstract,
or from an access failure.

## Exact object screened

The comparison object is the exact fixed two-dimensional Gaussian family in
`manuscript/r2_beta_phase/log_tail_section.tex`, Theorem `thm:log-tail`:

\[
F_\alpha(x,y)=e^{-x^2/2}(1+x^2)^\alpha y,
\qquad
P_{\alpha,\varepsilon}\propto
 e^{-F_\alpha(X,Y)^2/(2\varepsilon^2)}\,\gamma(dx)\gamma(dy).
\]

Its zero set is \(\mathbb R\times\{0\}\).  The normal coefficient is
positive at each finite base point and tends to zero along the zero set at
infinity.  The displayed theorem gives exact normalizer asymptotics and,
in its escaping regimes, total-variation convergence after a
family-dependent escaped coordinate.  The target is this explicit family,
not a theorem for arbitrary noncompact fibres.

A displayed comparator can directly subsume the central escaping statement
only if its actual hypotheses and conclusion jointly cover these four items:

| Label | Necessary feature |
| --- | --- |
| P | a normalized small-noise/Laplace/Gibbs probability law, or a theorem whose stated conclusion is strong enough to yield this one |
| U | an attained noncompact minimum fibre, or leading mass permitted to escape along one |
| N | normal coercivity that may deteriorate along that fibre at infinity |
| S | an escaped-coordinate limiting law; total variation is required for the strongest R7 conclusion |

This is an inclusion test, not a literature-completeness criterion.

## Readable primary-text rows

| Source and retained theorem locator | Primary-text integrity | What the read statement supplies | Direct result for R7 |
| --- | --- | --- | --- |
| Hwang (1980), Thms. 2.1 and 3.1, printed pp. 1179--1182 | retained six-page primary PDF, SHA-256 `b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf`; detailed transcription in `R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260916.md` | normalized tilt and ordinary weak limit, conditional on finitely many compact smooth minimum components and nonzero normal Hessian | `non-subsumed` at the read scope: U and N fail for the R7 line; S is not stated |
| Piterbarg--Fatalov (1995), Thms. 3.1--3.4 and Lemma 3.1, printed pp. 1164--1172 | Math-Net English primary PDF, 89 pages, SHA-256 `01d4b097ecd4428359011e2af469774aea68a88953d336729fe7d3f4c4f8b52a`; replay record `R7_PITERBARG_FATALOV_PRIMARY_THEOREM_COMPARISON_20260916.md` | the checked alternatives use a unique minimum, compact smooth manifold, or finitely many boundary minima and give scalar asymptotics | `non-subsumed` at the read scope: the noncompact minimum line is not an instance and no escaped-coordinate TV conclusion was read |
| Fatalov (2017), Condition B.2, Theorem 3, Lemma 5, printed pp. 463--468 | Math-Net primary PDF, SHA-256 `5eb0a9a22c996bb087e423e96361446e274ffc1adb386f7f1efb4977aae60874`; record `R7_FATALOV_2017_COMPACT_MINIMUM_MANIFOLD_PRIMARY_COMPARATOR_20260914.md` | compact one-dimensional minimizing manifold and unnormalised scalar asymptotic | `non-subsumed` at the read scope: U fails, and P/S are not supplied |
| Ellis--Rosen II (1981), Theorems 1 and 3 and Lemma 1(a), printed pp. 153--173 | Springer primary PDF, 29 pages, SHA-256 `8f12662bf8c298521b3666ac3461e60853232159a393a2913123141d71033b2d`; record `R7_ELLIS_ROSEN_II_PRIMARY_COMPARATOR_AUDIT_20260923.md` | compact smooth globally nondegenerate minimum manifold; unnormalised expansion and normalized bounded-continuous/weak limit | `non-subsumed` at the read scope: compactness/global normal nondegeneracy exclude the R7 mechanism, and S is not stated |
| Leger--Vialard (2023), Assumption 3.1 and Theorems 3.1/4.1, printed pp. 18--20 and 26--28 | readable author primary manuscript, SHA-256 `ca977c7d210d43b093f4122712563e02ca9f9e6e81dea4332e520b769588152d`; record `R7_GEOMETRIC_LAPLACE_PRIMARY_COMPARATOR_AUDIT_20260915.md` | unnormalised geometric expansion; one fixed positive normal quadratic bound on the whole tube | `non-subsumed` at the read scope: N fails because the R7 normal coefficient has infimum zero along the fibre; P and S are not supplied |
| Hasenpflug--Rudolf--Sprungk (2023), Assumption 3.1 and Thms. 3.6/3.8, printed pp. 6--9 | readable author manuscript, SHA-256 `57f9b9dfe8cb1d62644c4257d80ead549237aa2174496ebbf6d364bf68b2e375`; record `R7_WASSERSTEIN_CONCENTRATING_PRIMARY_COMPARATOR_AUDIT_20260915.md` | normalized concentrating measures on a finite union of compact minimum manifolds, with Wasserstein convergence | `non-subsumed` at the read scope: U/N fail under its compact/tube assumptions; S is Wasserstein rather than escaped-coordinate TV |
| Bras (2022), Thms. 3--6, author version pp. 5--8 | readable author version, SHA-256 `7f2e77420e86dd43feeaf0c7b7ba5d145aeb6698f1d758a655ca8f6deb5be179`; record `R7_BRAS_2022_DEGENERATE_GIBBS_PRIMARY_COMPARATOR_20260915.md` | normalized Gibbs laws near one or finitely many fixed minima, with off-ball separation or coercivity | `non-subsumed` at the read scope: R7 has zero-rate points arbitrarily far from the origin, so the stated premises fail; S is not supplied |

Each entry is a theorem-specific non-inclusion only.  It does not exclude an
unread theorem in the same source, a different source, or a result with a
weaker/stronger formulation that needs a separate componentwise comparison.

## Routes that cannot be scored

| Candidate | Current source condition | Required evidence before any comparison |
| --- | --- | --- |
| Athreya--Hwang (2010), *Gibbs measures asymptotics* | `source_limited`: the 2026-09-23 Springer PDF and article routes returned metadata/abstract HTML, not theorem pages; response facts in `R7_ATHREYA_HWANG_PUBLIC_ABSTRACT_REPLAY_20260923.md` | a lawful readable publisher, author, or library copy containing the relevant theorem hypotheses and conclusion |
| Ellis--Rosen I (1982) | `source_limited`: the tested AMS PDF endpoint returned a 5,618-byte Cloudflare challenge HTML object, SHA-256 `fb5e9b22dc2c005b951e2d709220d435b5ee77280f4b7e9270fc37aaa26e7978`; documented in `R7_ELLIS_ROSEN_II_PRIMARY_COMPARATOR_AUDIT_20260923.md` | readable theorem pages plus a comparison against P/U/N/S and the final R7 statement |

An abstract, bibliographic record, citation edge, or browser challenge is not
mathematical evidence for either inclusion or non-inclusion.

## Priority disposition

The evidence supports the limited statement that the seven displayed
primary-theorem scopes above do not directly instantiate the exact R7 family.
It does **not** support priority, originality, firstness, novelty, journal
ranking, Q2 status, or submission readiness.  Priority is therefore
`unverified`, both because the read set is finite and because two specifically
identified close routes remain `source_limited`.

A future update may change this status only after the final displayed R7
claim is frozen and any recovered candidate is compared from actual theorem
pages, with source hash, page locator, hypotheses, conclusion, and a
componentwise P/U/N/S decision recorded.
