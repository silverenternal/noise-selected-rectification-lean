# QT13 periodic-profile original-coordinate exploratory refinement

**Post-hoc, exploratory calculation:** the two smaller ε values were selected
*after* the 2026-10-08 `run_001` failed its pre-existing composite 5% gate.
They were not pre-registered as an independent confirmation. The new run
satisfying the same numerical thresholds does **not** make the original run or
any submission gate pass. This is numerical corroboration, not proof, an
interval-certified error estimate, an independent human review or sign-off.

The two original models, unnormalized residual likelihood, Gaussian prior,
finite evidence domain, 19 literal physical root boxes and split-point scheme
are unchanged. The retained `run_001` script and result files were not modified.
This run copies that script and changes only `EPSILONS` and `ORDERS` to
`[0.00625, 0.003125]` and `[48, 64, 96]`; compare it to the original to audit
that claim. The configuration is recorded in `config.resolved.yaml`; the script
uses the corresponding fixed constants rather than parsing the YAML.

To reproduce in a **copy of this directory** (the script overwrites local
`results.json` and `results.csv`):

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 numerical_check.py
python3 evaluate_acceptance.py
```

`results.json` records Python, platform, NumPy and SciPy versions, a UTC
creation timestamp, domain-tail bounds and all three orders. Its timestamp
means it need not be byte-identical on rerun. `results.csv` lists order-96
numbers and 64→96 refinements, matching the original script's rule of
reporting its last two orders. **The separate `acceptance.json` deliberately
uses order 64 and the original 48→64 refinement**, so that adding a 96-order
comparison cannot silently alter the previously stated threshold. It checks
both reported quantities against 5% and both evidence/root refinements
against 1%; 64→96 changes are shown separately. All four rows meet those
thresholds in this post-hoc run:

| profile | ε | second-evidence relative deviation at 64 | posterior/ε relative deviation at 64 | max 48→64 evidence/root relative change |
| --- | ---: | ---: | ---: | ---: |
| sine | 0.00625 | 2.4412% | 0.3134% | 6.94e−14 |
| sine | 0.003125 | 1.2056% | 0.1689% | 6.71e−14 |
| sine + sine³ | 0.00625 | 1.8305% | 0.3887% | 6.94e−14 |
| sine + sine³ | 0.003125 | 0.9033% | 0.2040% | 6.73e−14 |

The very small order-refinement differences are observed floating-point
changes, not rigorous quadrature-error bounds; subtraction in the
second-evidence metric can amplify other errors. `results.json` reports only
Gaussian prior bounds for domain truncation, not certified bounds on numerical
integration or the coefficient-oracle quadrature. See
`../../../../manuscript/QTDS/QT13_ORIGINAL_COORDINATE_REPLAY_20261124.md`
for the old run's failure (including the 5.0090% sine row) and further scope.
The events are fixed physical root boxes with `y∈[0.5,1.5]`, not the whole
second branch band. The sine-plus-cubic profile is not the compact-bump
same-local-map example used for the paper's Figure 3.

On this host a fresh temporary-directory replay yielded byte-identical
`results.csv` and `acceptance.json` (not claimed for JSON with a timestamp or
for other environments). SHA-256 values:

- `numerical_check.py`: `ec62611166188b33e437c6e8e05f642097a49c1ea680796e25101ccd81a301e3`
- `results.csv`: `e5c230308c6200d849761f18eabb46311b7714a59d5fd848e0c2699626ee5e27`
- `acceptance.json`: `f1eb09c7d93f5ce7092ac4b74da527c491f8706bcb573d96834739f5e21d20e7`
