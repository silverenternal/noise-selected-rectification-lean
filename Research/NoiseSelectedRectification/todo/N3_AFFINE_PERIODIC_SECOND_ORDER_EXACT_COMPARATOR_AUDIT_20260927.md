# Exact-theorem comparator: affine certified BL head and periodic isolated second order

Date: 2026-09-27. Status: scoped source audit, **not** a priority or
submission-readiness finding. This independent note does not change the N0
matrix, shared ledgers, or any project gate.

## Claims actually compared

| Lean claim | Exact scope | Exclusions that matter |
| --- | --- | --- |
| `N3AffineCertifiedPosteriorFiniteHeadBL20260927.exists_affineCertifiedAllocation_eventual_uniformBL_head` | For the concrete affine residual `(s,v) ↦ v` and Gaussian prior, one existential ball-provenance certified allocation `A` works for every accuracy: a finite union of **its own** ambient cells eventually approximates the true posterior integral uniformly over unit bounded-Lipschitz tests. | It is a finite-head restriction estimate, not an identified limiting posterior law, a general NSR-S theorem, or a canonical selected-cell result. |
| `N2PeriodicExplicitIsolatedSecondOrderAtoms20260927.periodicExplicitGaussianIsolatedCell_secondOrder_tendsto_normalized` | For each fixed isolated cell `i+1` of the **separate explicit** periodic Plane atlas, its actual Gaussian-prior likelihood divided by `epsilon²` tends to `exp(-((periodicIsolatedIndex i)^2+1)/2)/π`. | It is a local two-dimensional coefficient, not the sheet's first-order term, a full-evidence second-order expansion, or a canonical selected-cell coefficient. |
| `N2PeriodicExplicitIsolatedAggregateSecondOrder20260927.explicitIsolatedUnionLikelihood_secondOrder_tendsto` | The entire union of those explicit isolated cells has a second-order coefficient equal to the sum of the fixed-cell coefficients, using a summable Gaussian envelope. | The sheet remainder has not been shown to be `o(epsilon²)`, so this is not a full-evidence second-order coefficient. |

## Primary-source comparison

| Source and checked item | Relation to exact claims | Verdict |
| --- | --- | --- |
| De Bortoli--Desolneux, [arXiv:2110.12922v2](https://arxiv.org/pdf/2110.12922v2), H1/H2, Theorems 1 and 3, Corollary 2 (PDF pp. 5--8) | Gives quantitative `W₁` posterior convergence for norm-like potentials, including a weighted density `Ψ` in Theorem 3. H1 requires `F` to grow at least polynomially at infinity and its zero fibre is consequently compact. The affine `F(s,v)=v` and periodic sheet `F` both have noncompact zero fibres, so H1 fails. The source nevertheless directly covers the *type* of normalized posterior conclusion in more coercive settings. | **Known posterior-law machinery; no direct theorem-level subsumption established for these noncompact examples.** The affine BL-head lemma must not be advertised as new merely because it uses certified cells. |
| Ievlev, [arXiv:2608.02626v1](https://arxiv.org/html/2608.02626v1), setup/Assumptions 2.1 and 2.3, Theorem 3.23, §9 | Assumes a compact minimum set and a finite supplied adapted normal-cell disintegration. Theorem 3.23 sums already-established piecewise expansions `(3.54)`; it does not supply the countable periodic envelope or explicit cells here. Its introduction explicitly says normalized posterior limits follow from positive leading coefficients, and §9 gives a mixed continuous/atom posterior example. | **Strong structural comparator.** The older matrix's scalar-Theorem-3.23 distinction is valid only for that theorem, not as a claim that the paper never treats posterior laws or mixed components. No priority follows from differing compactness/cell hypotheses. |
| Léger--Vialard, [*A Geometric Laplace Method*](https://doi.org/10.2140/paa.2023.5.1041), Assumption 2.1 and main expansion, as recorded in `P1_PRIOR_ART_COMPARATOR_MATRIX.md` | Provides a local normal Gaussian/Laplace expansion under a single smooth graph, uniform tube, and exterior gap. The isolated periodic coefficient's `epsilon²` scaling and Gaussian determinant factor are standard local Laplace content. It does not itself assert this exact countable explicit atlas coefficient series. | **Local coefficient known in method and type; the particular formalized periodic instance is application-level unless a stronger mathematical distinction is shown.** |
| Minea--Păltănea, [publisher PDF](https://rms.unibuc.ro/bulletin/pdf/58-1/articol_7.pdf), Theorems 1--3 (verified recovered copy and page locators in `todo/G1_MINEA_PALTANEA_PRIMARY_RECOVERY_20260913.md`) | Treats countably many isolated maxima and proves that local coefficients alone may leave an endpoint mass `B`; Theorem 3 supplies a summable inverse-chart majorant sufficient to eliminate it. This is a one-dimensional compact scalar setting rather than the periodic Plane posterior, but it already has the key countable coefficient/tail logic. | **Countable dominated assembly is known; do not call the periodic `tsum` step novel.** The exact two-dimensional model and explicit Gaussian coefficients are not stated there. |
| Cottom--Olsson, [arXiv:2606.09594v1](https://arxiv.org/abs/2606.09594v1), Assumption 2/Theorem 1 as recorded in `P2_N0_COMPARATOR_MATRIX.md` | Distinguishes a residual posterior from a graph lift under a unique nonsingular solution graph. It does not provide the periodic mixed fibre or the affine allocation-specific finite-head statement. | **Target-measure guard:** retain “residual posterior”; no novelty decision. |

The affine example is especially weak as a novelty vehicle: with the standard
product Gaussian prior and residual `v`, its posterior factors into an
unchanged standard Gaussian tangential coordinate and a centered normal
Gaussian with variance `epsilon²/(1+epsilon²)`. The certified-cell theorem is
valuable as a same-allocation formalization check, but this elementary
factorization already explains its posterior tightness. No historical
priority claim should rest on the finite-head packaging.

## Open comparison and mathematical gates

1. **Known:** local nondegenerate Gaussian coefficients, posterior convergence
   in coercive norm-like settings, and countable dominated coefficient
   assembly all have primary-source precedents above.
2. **Possible project-specific contribution, not established as new:** the
   exact periodic coefficient and countable union are proved for literal cells
   of a noncompact explicit Plane atlas under the actual Gaussian prior.
   Whether an older noncompact periodic-fibre theorem states this result, or
   a general theorem immediately subsumes it, remains unverified.
3. **Not yet proved:** a second-order expansion of the *full* periodic evidence;
   the sheet's `epsilon²` remainder must be controlled before adding the
   isolated union coefficient. Also unproved here is equivalence with the
   live canonical selector's cellwise coefficients or a general NSR-S theorem.
4. **Final priority gate:** run a broader theorem-level search on noncompact
   periodic/clean fibres and second-order posterior Laplace expansions only
   after the exact final theorem statement is fixed. A source mismatch in this
   limited corpus is not evidence of firstness or publication readiness.

Primary URLs were rechecked live on 2026-09-27: the arXiv metadata for
`2606.09594`, `2608.02626`, and `2110.12922` resolved; the Ievlev HTML and
De Bortoli--Desolneux v2 PDF were read at the cited locations. The
Léger--Vialard and Minea theorem details in this note rely on the repository's
existing primary-text audits, not a fresh full-text read today.
