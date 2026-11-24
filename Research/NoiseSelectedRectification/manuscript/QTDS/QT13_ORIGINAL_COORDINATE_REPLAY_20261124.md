# QT13: original-coordinate periodic-profile quadrature replay

Date: 2026-11-24. This is a numerical reproducibility and scope check, not a
proof, certified quadrature, or independent human review. The retained
October results and script were not modified.

## What the calculation actually integrates

The frozen run at `outputs/periodic_profile_numerics/2026-10-08/run_001/`
integrates the original-coordinate, **unnormalized** density

`(2π)^(-1) exp(-(s²+y²)/2) exp(-y²(g(s)²+(y-1)²)/(2ε²))`

by tensor Gauss–Legendre rules. The two profiles are `g₁(s)=sin(πs)` and
`g₂(s)=sin(πs)+sin³(πs)`. Evidence is cut to `[-10,10]×[-8,8]`; the
physical root event is the union over integer labels `n=-9,…,9` of
`[n-1/4,n+1/4]×[1/2,3/2]`. These rectangles are disjoint. The script's
`8ε` split points help quadrature; they are not the box boundaries. The
normalization of the physical union is its direct integral divided by direct
evidence. `rare_posterior_over_epsilon` divides this probability by ε.

For both displayed profiles the roots are integers and the derivative at
any root has absolute value π; their predicted isolated-root coefficient is
`A=Σ_n exp(-(n²+1)/2)/π ≈ 0.48394145162765223` in the script's convention; the script truncates that series to `n=-15,…,15`.
The leading sheet coefficient is `L = E[(1+g(S)²)^(-1/2)]`. The run compares
`(Eε-Lε)/ε²` to `A`, and physical-root posterior probability/ε to `A/L`.
The independent coefficient computation and the displayed finite-ε
integrals are different calculations, but they share the model and numerical
software and are not a theorem verification.

A root-box union is **not** the entire `y≈1` band used in the new general
branch criterion, nor does it directly compute the limiting entrance atom in
Figure 3. Its second profile also differs from the Figure 3 compact-bump
profile; although these profiles have the same roots and derivative at each
root, `sin+sin³` and `sin` do not coincide on a neighborhood of the origin.
Thus these numerical tables cannot certify the whole-band estimate or the
same-local-map example. They are relevant as original-coordinate checks of
isolated-root allocation for the two explicitly specified profiles.

## Exact replay and original acceptance criterion

The script SHA-256 is
`be1187372c13acad63f7c8c2ef09ad083a5b104536390577bba55a38c65fa5c2`;
retained `results.csv` SHA-256 is
`586b67edada142666a1a292d6b0413580d3ed8a780f134c5d0a545ba9bfc6a43`.
A copy was run in a fresh temporary directory with
`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 numerical_check.py`.
The 10-row regenerated CSV matched the retained CSV byte for byte on this
host. JSON contains execution-time metadata, so byte identity was not
claimed for JSON.

The original `config.resolved.yaml` requires both of the *two smallest*
listed ε values, for both profiles, to be within 5% of `A` on the
second-evidence metric and within 5% of `A/L` on the posterior metric, plus
48→64 order refinement at most 1%. **That original composite criterion is
not met**: at ε=0.025 the second-evidence errors are 10.5919% and 7.9907%;
at ε=0.0125 they are 5.0090% and 3.7625% for the sine and sine-plus-cubic
profiles respectively. The 0.0125 sine result is slightly above, not at or
below, the specified 5% threshold. The posterior and order-refinement rows at
both listed ε values meet their respective numerical thresholds. No original
result was reclassified or edited.

## Additional smaller-ε exploration

A temporary copy of the same script was changed only to
`EPSILONS = [0.00625, 0.003125]` and `ORDERS = [48, 64, 96]`, then run
with the same single-threaded command. It writes only into the temporary
folder. The last order gives:

| Profile | ε | `(Eε-Lε)/ε²` | relative deviation from A | `(root mass/Eε)/ε` | relative deviation from A/L |
| --- | ---: | ---: | ---: | ---: | ---: |
| sine | 0.00625 | 0.4957553104 | 2.4412% | 0.5780128190 | 0.3134% |
| sine | 0.003125 | 0.4897760114 | 1.2056% | 0.5788503560 | 0.1689% |
| sine + sine³ | 0.00625 | 0.4927999280 | 1.8305% | 0.6814554549 | 0.3887% |
| sine + sine³ | 0.003125 | 0.4883129860 | 0.9033% | 0.6827187707 | 0.2040% |

On these four rows the 64→96 relative changes of evidence and root mass are
at most `9.1e-15` and `3.4e-14`, respectively. Those are observed
refinement differences, **not certified quadrature error bounds**, and they
do not retroactively make the original configuration pass. Absolute omitted
prior mass for evidence is bounded by `erfc(10/√2)+erfc(8/√2)`; for omitted
root labels it is bounded by `erfc(9.75/√2)`, since the likelihood is at most
one. These are truncation bounds, not bounds for tensor quadrature or for the
subtractive cancellation in the second-evidence metric. The finer exploration
is consistent with the predicted asymptotic behavior but cannot prove it.
