# JMAA Reference Expansion Candidate List

Purpose: collect a verified 25-entry bibliography candidate set for the
noise-selected rectification manuscript. This file is a staging document only;
it does not modify the LaTeX bibliography.

## Scope

The current manuscript has seven references. They are preserved below and
expanded with material that supports the paper's four reviewer-facing threads:

- Bayesian inverse problems and small-noise posterior concentration.
- Geometric Laplace methods, area/coarea formulae, and Hausdorff measure.
- Noncompact, countable, stratified, or singular asymptotic regimes.
- Manifold-supported sampling and Lean/mathlib formal verification context.

## Important Metadata Note

The current manuscript lists the CoCoS preprint with an extra author
`Y. Wu`. The arXiv metadata checked for arXiv:2606.04804 lists the authors as
Jian Xu, Delu Zeng, John Paisley, and Qibin Zhao. When this list is moved into
LaTeX, keep the original reference topic but correct the author metadata.

## Candidate 25 References

1. A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica
   **19** (2010), 451--559. DOI: 10.1017/S0962492910000061.
   Source: <https://doi.org/10.1017/S0962492910000061>
   Use: baseline Bayesian inverse-problem formulation and posterior
   well-posedness.

2. F. Leger and F.-X. Vialard, *A geometric Laplace method*, Pure and Applied
   Analysis **5** (2023), no. 4, 1041--1080. DOI: 10.2140/paa.2023.5.1041.
   Source: <https://doi.org/10.2140/paa.2023.5.1041>
   Use: closest regular-geometric Laplace comparator.

3. B. Minea and E. Paltanea, *Laplace's method for the case of a countably
   infinite set of global maximum points*, Bulletin mathematique de la Societe
   des Sciences Mathematiques de Roumanie **58(106)** (2015), no. 1, 81--94.
   Source: <https://rms.unibuc.ro/bulletin/volumes/58-1/node8.html>
   Use: countably many extrema and noncompact tail comparison.

4. P. Ievlev, *Laplace asymptotics near stratified minimum sets*,
   arXiv:2608.02626 (2026).
   Source: <https://arxiv.org/abs/2608.02626>
   Use: closest stratified-Laplace comparator; distinguish supplied adapted
   disintegration from the manuscript's F-side derivation.

5. K. X. Au, M. M. Graham, and A. H. Thiery, *Manifold lifting: scaling Markov
   chain Monte Carlo to the vanishing noise regime*, Journal of the Royal
   Statistical Society Series B **85** (2023), 757--784. DOI:
   10.1093/jrsssb/qkad023.
   Source: <https://doi.org/10.1093/jrsssb/qkad023>
   Use: vanishing-noise manifold concentration and lifted sampling context.

6. J. Xu, D. Zeng, J. Paisley, and Q. Zhao, *The right measure for
   physics-constrained generation: a co-area correction for posterior-consistent
   PDE inverse problems*, arXiv:2606.04804 (2026).
   Source: <https://arxiv.org/abs/2606.04804>
   Use: coarea/Fixman correction and hard-constraint posterior calibration.

7. J. Cottom and E. Olsson, *Constraint residuals, graph posteriors, and
   determinant-corrected full-space targets in Bayesian inverse problems*,
   arXiv:2606.09594 (2026).
   Source: <https://arxiv.org/abs/2606.09594>
   Use: residual posterior versus graph-lifted target; determinant correction
   comparator.

8. M. Dashti and A. M. Stuart, *The Bayesian approach to inverse problems*, in
   R. Ghanem, D. Higdon, and H. Owhadi (eds.), Handbook of Uncertainty
   Quantification, Springer, 2017.
   Source: <https://arxiv.org/abs/1302.6989>
   Use: broader Bayesian inverse-problem background beyond Stuart's Acta
   Numerica review.

9. C. Schillings, B. Sprungk, and P. Wacker, *On the convergence of the
   Laplace approximation and noise-level-robustness of Laplace-based Monte
   Carlo methods for Bayesian inverse problems*, Numerische Mathematik
   **145** (2020), 915--971. DOI: 10.1007/s00211-020-01131-1.
   Source: <https://doi.org/10.1007/s00211-020-01131-1>
   Use: small-noise Laplace approximation in Bayesian inverse problems.

10. T. Helin and R. Kretschmann, *Non-asymptotic error estimates for the
    Laplace approximation in Bayesian inverse problems*, Numerische Mathematik
    **150** (2022), 521--549. DOI: 10.1007/s00211-021-01266-9.
    Source: <https://doi.org/10.1007/s00211-021-01266-9>
    Use: finite-noise error estimates and nonlinear-forward-map sensitivity.

11. T. Bui-Thanh, O. Ghattas, J. Martin, and G. Stadler, *A computational
    framework for infinite-dimensional Bayesian inverse problems. Part I: The
    linearized case, with application to global seismic inversion*, SIAM Journal
    on Scientific Computing **35** (2013), no. 6, A2494--A2523. DOI:
    10.1137/12089586X.
    Source: <https://doi.org/10.1137/12089586X>
    Use: large-scale inverse-problem posterior computation and linearized
    Gaussian structure.

12. S. L. Cotter, G. O. Roberts, A. M. Stuart, and D. White, *MCMC methods for
    functions: modifying old algorithms to make them faster*, Statistical
    Science **28** (2013), no. 3, 424--446. DOI: 10.1214/13-STS421.
    Source: <https://doi.org/10.1214/13-STS421>
    Use: function-space posterior sampling with Gaussian reference measures.

13. M. Hairer, A. M. Stuart, and S. J. Vollmer, *Spectral gaps for a
    Metropolis-Hastings algorithm in infinite dimensions*, Annals of Applied
    Probability **24** (2014), no. 6, 2455--2490. DOI: 10.1214/13-AAP982.
    Source: <https://arxiv.org/abs/1112.1392>
    Use: dimension-independent Markov chains under Gaussian reference geometry.

14. T. Cui, K. J. H. Law, and Y. M. Marzouk, *Dimension-independent
    likelihood-informed MCMC*, Journal of Computational Physics **304** (2016),
    109--137. DOI: 10.1016/j.jcp.2015.10.008.
    Source: <https://arxiv.org/abs/1411.3688>
    Use: likelihood-informed low-dimensional structure in high-dimensional
    posterior computation.

15. A. Beskos, M. Girolami, S. Lan, P. E. Farrell, and A. M. Stuart,
    *Geometric MCMC for infinite-dimensional inverse problems*, Journal of
    Computational Physics **335** (2017), 327--351. DOI:
    10.1016/j.jcp.2016.12.041.
    Source: <https://doi.org/10.1016/j.jcp.2016.12.041>
    Use: geometry-aware MCMC and manifold-informed posterior exploration.

16. P. Diaconis, S. Holmes, and M. Shahshahani, *Sampling from a manifold*, in
    Advances in Modern Statistical Theory and Applications: A Festschrift in
    Honor of Morris L. Eaton, IMS Collections **10** (2013), 102--125. DOI:
    10.1214/12-IMSCOLL1006.
    Source: <https://doi.org/10.1214/12-IMSCOLL1006>
    Use: manifold-supported distributions and area-formula motivation.

17. M. Brubaker, M. Salzmann, and R. Urtasun, *A family of MCMC methods on
    implicitly defined manifolds*, Proceedings of AISTATS 2012, PMLR **22**
    (2012), 161--172.
    Source: <https://proceedings.mlr.press/v22/brubaker12.html>
    Use: implicitly defined constraint manifolds and constrained sampling.

18. H. Federer, *Curvature measures*, Transactions of the American Mathematical
    Society **93** (1959), no. 3, 418--491. DOI:
    10.1090/S0002-9947-1959-0110078-1.
    Source: <https://doi.org/10.1090/S0002-9947-1959-0110078-1>
    Use: foundational reach, area/coarea, and geometric-measure background.

19. L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre
    for Mathematical Analysis, Australian National University, vol. 3, 1983.
    Source: <https://projecteuclid.org/proceedings/pcma/1416406261>
    Use: injective area formula and Hausdorff-measure proof infrastructure.

20. L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of
    Functions*, CRC Press, 1992; revised edition, 2015.
    Source: <https://doi.org/10.1201/b18333>
    Use: standard area/coarea and fine-measure-theory reference.

21. P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces: Fractals
    and Rectifiability*, Cambridge University Press, 1995.
    Source: <https://www.cambridge.org/core/books/geometry-of-sets-and-measures-in-euclidean-spaces/3E3DDE579ABAEEC863B8964D68DCC72F>
    Use: rectifiability, Hausdorff measure, and Radon-measure geometry.

22. R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics
    **60** (1954), no. 2, 248--261.
    Source: <https://www.jstor.org/stable/1969631>
    Use: Morse-Bott critical manifolds and positive-dimensional minima.

23. S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*,
    Cambridge University Press, 2009.
    Source: <https://doi.org/10.1017/CBO9780511800474>
    Use: singular posterior asymptotics and why the present theorem is not a
    general singular-learning result.

24. L. de Moura, S. Kong, J. Avigad, F. van Doorn, and J. von Raumer, *The
    Lean theorem prover (system description)*, in Automated Deduction--CADE-25,
    Lecture Notes in Computer Science **9195**, Springer, 2015, 378--388. DOI:
    10.1007/978-3-319-21401-6_26.
    Source: <https://doi.org/10.1007/978-3-319-21401-6_26>
    Use: formal verification tool citation.

25. The mathlib Community, *The Lean mathematical library*, Proceedings of the
    9th ACM SIGPLAN International Conference on Certified Programs and Proofs
    (CPP 2020), 367--381. DOI: 10.1145/3372885.3373824.
    Source: <https://doi.org/10.1145/3372885.3373824>
    Use: mathlib citation for the Lean formalization layer.

## Suggested Placement When Later Updating LaTeX

- Introduction and Bayesian inverse-problem background: 1, 8--15.
- Geometric Laplace and comparator paragraph: 2--4, 18--23.
- Manifold and hard-constraint posterior discussion: 5--7, 16--17.
- Formalization paragraph or reproducibility supplement: 24--25.

Do not cite all entries in a single paragraph. The safest JMAA revision is to
add them where the manuscript already discusses the corresponding theorem
boundary, so the expansion reads like scholarship rather than padding.
