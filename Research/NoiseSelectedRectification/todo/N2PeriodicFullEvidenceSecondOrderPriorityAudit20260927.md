# Public primary-source audit: periodic Gaussian-prior evidence through second order

Audit date: 2026-09-27. Target claim: the **actual normalized Gaussian-prior**
evidence of the periodic mixed-codimension residual has
`E(ε)=L ε+A ε²+o(ε²)` as `ε↓0`, with `L>0` from the sheet and
`A=∑' i exp(-((periodicIsolatedIndex i)^2+1)/2)/π>0` from countably many
isolated boxes. The Lean proof uses the separate explicit Plane atlas; it
does not establish canonical selected allocation.

## Primary sources inspected

1. Shaowei Lin, *Ideal-Theoretic Strategies for Asymptotic Approximation of
   Marginal Likelihood Integrals*, arXiv:1003.5338 (first posted 2010;
   published 2017, DOI: 10.18409/jas.v8i1.47),
   https://arxiv.org/abs/1003.5338. I inspected the original preprint PDF,
   especially pages 10–11, including equation (7) and Theorem 2.10.
   Theorem 2.10 proves an asymptotic expansion for `∫_Ω exp(-N|f|)|φ|`
   on a **compact semianalytic** parameter set with nearly analytic
   amplitude, with exponents and coefficients linked to zeta-function poles.
   Page 10 also discusses stratifications by local RLCT. This is substantive
   prior art for higher-order Laplace/evidence asymptotics. Its stated
   compact-domain theorem does not itself give the coefficient for this
   noncompact periodic model with infinitely many isolated roots and a
   Gaussian prior, and no such example appears in the inspected passages.

2. Mathias Drton and Martyn Plummer, *A Bayesian Information Criterion for
   Singular Models*, arXiv:1309.0911 (first posted 2013; published 2017,
   DOI: 10.1111/rssb.12187), https://arxiv.org/abs/1309.0911.
   I inspected the original preprint PDF, especially page 6, equation (2.6)
   and Remark 2.1. The paper states the established singular-model
   log-marginal-likelihood scale involving the learning coefficient and
   multiplicity, citing Watanabe (2009), and notes the difficulty of
   higher-order approximations in statistically relevant singular models.
   Its model-selection theorem is a different asymptotic setting and does
   not identify this periodic small-noise `ε²` coefficient.

These papers establish that neither singular evidence asymptotics nor
higher-order Laplace expansions are new as broad methods. The present audit
does not equate the exact periodic theorem with either paper's theorem.

## Targeted discovery checks

The public arXiv API returned no entries for exact/combined searches
`"periodic mixed codimension"`, `"noise selected rectification"`,
`"Gaussian prior" AND "isolated" AND "sheet"`, and
`"periodic" AND "codimension" AND "likelihood"` on 2026-09-27.
Crossref title queries for `noise-selected rectification`,
`periodic mixed codimension Gaussian evidence`, and
`Gaussian prior isolated sheet second order` returned unrelated top hits.
These searches are title/metadata/abstract limited and are not a proof of
absence from the literature. No source inspected here states the exact
model and coefficient, but a comprehensive priority claim would require
broader full-text, older mathematical-literature, and related-model review.

**Permitted wording:** “We prove a model-specific, exact second-order
small-noise evidence expansion for the periodic Gaussian-prior witness.”
Do not say “first”, “novel”, or “previously unknown” on this audit alone.
