# QTDS contribution, proof and presentation revision

The revision starts from the 46-page working review. The abstract, introduction,
conclusion, and editor letter now lead with a concrete dynamical distinction.
The bump changes the residual weights and the selected normal marginal while
preserving the entire one-step preimage and the local map. At finite parabolic
times this changes the path distribution and, for sufficiently small scaled
radii, the mass at zero in the noise-scale entrance law. At supercritical times
the path limit retains the sign of the normal coordinate and loses its magnitude.
The sub-noise entrance time converges after rescaling to a constant. This is the
reason to compare all three regimes.

The literature comparison credits two substantive antecedents. [Martin, Tang
and Chialvo (2025)](https://journals.aps.org/prresearch/abstract/10.1103/73cc-j6mx)
include the exact scalar family as the quadratic case of their polynomial map
and derive finite-time scaling near the flip. [Joannides and Le Gland
(2002)](https://link.springer.com/article/10.1023/A:1013737907166) describe
concentration on a manifold of minima in the published abstract. Their
[1999 author report](https://inria.hal.science/inria-00072997/file/RR-3675.pdf)
additionally documents normal-rescaling limits, discussion of components of
different dimensions, and a noncompact example. The published full text
remains unverified. The manuscript claims the explicit coupling and example
proved here. The comparison does not establish historical priority or exhaust
possible reductions to earlier results. See also the preceding source,
report-implication and published-version access audits.

## Proof checks against the revised source

| Claim | Dependency and check |
| --- | --- |
| Global selection and the joint normal law | In the sheet, the rescaled normal kernel is bounded by an integrable product Gaussian, even when the profile is unbounded. The roots have a common cell-energy lower bound. Root separation gives a Gaussian-summable count, and the exterior gap suppresses the remaining plane. The normalizer is asymptotic to a positive constant times the noise scale. This also controls the contribution of the discarded regions when testing the scaled initial pair. |
| Spatial bounded-Lipschitz rate | The old remark asserted that a rate requires extra global regularity. The revised argument obtains an order-noise bound directly, using the Lipschitz displacement of a test, a mean-value estimate for the normal kernel and the existing root-cell and exterior estimates. It needs no derivative estimate in the tangential variable. This is a paper proof and makes no claim about expanded Lean coverage. |
| Basin and finite-window parity paths | The scalar basin comes from the scalar recursion. Global boundedness of the profile separately controls the fibre. The uniform scalar error on compact scaled initial data is obtained from the two-step Euler comparison. Starting the planar paths at iterates 2 and 3 controls the fibre uniformly in its initial coordinate. Tightness permits truncation and the basin exterior has vanishing mass for the simultaneous limit. |
| Supercritical paths | The reciprocal-square increment is uniform throughout the even orbit on each initial annulus. It gives the direct diagonal limit before interpolation. Positive observation time and the absence of a zero atom in the initial normal limit justify inversion and initial-data truncation, respectively. |
| Both first-entrance regimes | For the noise-scale threshold, comparison with the two nearby limiting levels now brackets the first hit uniformly on bounded initial normal data. It covers initial hits, exact threshold values, and the rounding to the discrete grid. For smaller targets, the even magnitudes decrease and the odd magnitudes have a uniform lower comparison to their preceding even magnitudes. This excludes every premature hit before the lower time bound. Both statements concern the base coordinate. |
| Branch comparison and parameter window | On each branch the mass follows from its own dominated integral. The bump gives strictly different normal densities at zero, and injectivity of the finite-time flow transfers the different marginal laws. In the parameter window, the moving likelihood and iterated map use the same parameter. The exact two-step polynomial was also checked symbolically. The compact Euler bootstrap and whole-plane likelihood comparison are used before truncation of the selected initial states. |

The introduction drops the duplicate notation table and leads readers from
normalization to paths to entrance. The explicit admissibility hypotheses
remain at the start of the profile section. All theorem statements, figures
and the parameter-window extension remain in the manuscript. The proof audit
is model-assisted. Author declarations and the final choice of supplementary
files still follow the main submission checklist.
