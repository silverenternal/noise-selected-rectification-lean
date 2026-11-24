# QT03 independent numerical implementation cross-check

2026-11-24. This is a model-assisted numerical check of Figure 3 at the single
threshold `a = 0.5`, not a proof, an interval-certified quadrature, or an
independent human review. It does not establish a sign on the whole plot.

The separate script `QT03_MPMATH_CROSSCHECK_20261124.py` uses mpmath at 40
working decimal digits and integrates on `[-10,10]`, splitting at the bump
support and several additional points. It independently computes both
normalizers and numerators from the formula in `README_QT03.md`, using
mpmath's quadrature rather than the figure generator's SciPy/QUADPACK.
Run from any directory using `python3 <path>/QT03_MPMATH_CROSSCHECK_20261124.py`;
the script only prints results and does not overwrite figures or data.

| Quantity | mpmath result (rounded for reporting) | Figure CSV |
| --- | ---: | ---: |
| `A_1` | 0.8346268420586034 | — |
| `A_2` | 0.8182571748070174 | — |
| `P_1` | 0.4498042927035948 | 0.4498042927035947 |
| `P_2` | 0.4520897434623352 | 0.4520897434623351 |
| `P_2-P_1` | 0.00228545075874044 | approximately 0.0022854507587404 |

Both numerator and normalizer integrands lie between zero and the standard
normal density. The omitted absolute tail of each integral is bounded by
`erfc(10/sqrt(2)) < 1.524e-23`; this bound does not certify the numerical
quadrature error. The apparent agreement across implementations and extra
printed digits are not rigorous error bounds. The strict small-threshold
comparison remains a separate analytic claim needing human review.
