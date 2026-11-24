# R7 exact-proof adversarial audit (2026-09-23)

**Status: current-source, scope, normalization, and formal-interface audit.**
This is a traceability review of the source actually included by
`manuscript/r2_beta_phase/log_tail_main.tex`. It establishes only the
verdicts stated below. It does not establish priority, originality, a journal
classification, or a submission gate.

## Object, method, and verdict vocabulary

The root source has SHA-256
`e80716d9b98e6a5884bd4cc1df7186ee5d56dee3833741d22c81d14b3cd9b99f`.
It has **fourteen**, rather than thirteen, `\input` commands: the main
section, twelve mathematical extension files, and the Lean appendix. The
audit read all fourteen inputs and counted sixteen displayed theorem or
proposition environments in the mathematical source.

- **verified (source proof)** means the current displayed theorem has an
  immediately following conventional `proof` environment, and this review
  checked its stated reference measure/density normalization, applicable
  coordinate map, and limiting probability-density normalization.
- **verified (Lean)** means the named file compiled in this audit and its
  printed axiom report contains only `propext`, `Classical.choice`, and
  `Quot.sound` (no `sorryAx`).
- **conditional** means that the statement is an implication from its
  displayed hypotheses or depends on an explicitly named unproved interface.
- **open** means no current registered result supplies the claimed edge.

The source compile was replayed twice on 2026-09-23:

```sh
cd manuscript/r2_beta_phase
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

Both commands exited zero. The log has no `undefined`, `Warning`, `Overfull`,
`Underfull`, or `!` diagnostic. The resulting PDF is a 25-page, unencrypted
A4 document, SHA-256
`d1bc8fb178764fc130c64bd599ac77fbefb6d059807213ce659d0533f5b3d7cb`.
This checks rendering and cross-references; it is not analytic proof evidence.

## Theorem-to-proof map

| Included source and displayed result | Direct proof and checked mathematical boundary | Verdict |
| --- | --- | --- |
| `log_tail_section.tex`, Theorem `thm:log-tail` | Equations (1)--(3) give the conditional-Gaussian reduction against the `t=X^2` density. The two square-root branches cancel the Jacobian half-factor, so `Z=epsilon K/sqrt(2 pi)` is correctly normalized. Its three cases use dominated convergence/Scheffe (`alpha>1/2`), monotone soft cutoff plus a scaled density (`alpha<1/2`), and `u=log(1+t)` with bounded cutoff loss (`alpha=1/2`). TV is for the displayed pushforward coordinates, never the untransformed joint `(X,Y)` posterior. | **verified (source proof)** |
| `log_tail_supercritical_microscopic_extension.tex`, Proposition `prop:log-tail-microscopic` | The fibre map is used only at fixed finite `x`, where it is bijective. Its Jacobian produces `(1+x^2)^(-alpha)` and the residual multiplier lies in `(0,1]`; bounded convergence and Scheffe give the `(X,F/epsilon)` TV limit. | **verified (source proof)** |
| `log_tail_bounded_coefficient_stability_extension.tex`, Proposition `prop:bounded-coefficient` | The global two-sided bound on Borel `c` makes `B_{alpha,c}` finite and preserves the pointwise bounded-multiplier argument. The limit correctly retains `c(x)^(-1)`. | **verified (source proof)** |
| `log_tail_critical_asymmetric_tails_extension.tex`, Proposition `prop:critical-asymmetric` | The signed square/log map retains a factor `1/2` on each branch. Tail squeezing gives branch mass `A_L/(2c_s)`, hence the evidence constant and reciprocal-coefficient sign law. | **verified (source proof)** |
| `log_tail_logpower_critical_phase_extension.tex`, Proposition `prop:logpower` | Squaring the coefficient forces the `2 eta log b` cutoff term. `H_eta` makes the escaped coordinate uniform. This is an explicit `[log(e+x^2)]^eta` family, not a slowly-varying-function theorem. | **verified (source proof)** |
| `log_tail_logpower_asymmetric_coefficient_extension.tex`, asymmetric log-power proposition | The proof retains the branch half-factor and reciprocal-tail weights. A positive global lower bound controls deletion of a fixed head; the shifted comparison is invoked only for fixed constants. | **verified (source proof)** |
| `log_tail_coefficient_oscillation_boundary_extension.tex`, oscillation proposition | Alternating blocks cover all positive cumulative mass. Terminal-block dominance gives distinct positive-sign subsequential limits `1/2` and `1/3`; failure of a marginal rules out the claimed joint-TV limit. | **verified (source proof)** |
| `log_tail_two_sided_sign_ratio_criterion_extension.tex`, reciprocal-cumulative criterion | Equation (26) is uniform over the bounded coefficient range; linear lower bounds on both `A_s` control ratio errors. The converse uses that the cutoff coordinate traverses every sufficiently large `M`. It proves only a sign-marginal criterion. | **verified (source proof)** |
| `log_tail_codimension_two_escape_extension.tex`, `prop:power-cutoff` | The mean-value estimate has the stated `p` dependence. In the later use, `p=2/d` and `a=b_s^d`, giving `(a^p+e^S)^(1/p)=(b_s^2+e^S)^(d/2)` exactly. | **verified (source proof)** |
| same file, Theorems `thm:fixed-codimension` and `thm:fixed-codimension-joint` | Gaussian integration has one full copy of each signed half-line; no extra `1/2` belongs in (26). The `W=F/epsilon` map gives the stated branch density. The cumulative maps are absolutely continuous and strictly increasing, and clipped tail atoms enter the TV bound. The quantitative law is for the defined cumulative coordinate, not generally for `|X|/T_L`. | **verified (source proof)** |
| `log_tail_anisotropic_fixed_codimension_extension.tex`, two anisotropic theorems | Singular-value bounds give the determinant head-deficit/tail bounds. The Borel linear fibre map is applied branchwise with the claimed determinant Jacobian. The scope is fixed finite `d` and uniformly invertible `A_s(t)`. | **verified (source proof)** |
| `log_tail_fixed_codimension_polynomial_phase_extension.tex`, fixed-codimension polynomial theorem | Determinant factoring yields `q=d beta`, `D_L=(1+e^S)^(-d/2)`, and (39). At `q=1/2`, `S=(r(t)-r(T_L))/d`; all limiting densities in (46)--(48) have mass one before Scheffe is applied. | **verified (source proof)** |
| `log_tail_fixed_matrix_polynomial_phase_extension.tex`, static-matrix theorem | `|det A|^(-1)` occurs once in (49). The inequalities in (50) have the stated directions, and the normal-coordinate residual is `|A^(-1)w|^2`. Only a fixed invertible matrix is covered. | **verified (source proof)** |
| `log_tail_branch_fixed_matrix_polynomial_phase_extension.tex`, branch-matrix theorem | Formula (55) retains a `1/2` per signed half-line. The `a_s=|det A_s|^(-1)` factors produce the evidence constants and biased sign law. Formula (58) is a density in `(sign,|x|,w)` coordinates, so Scheffe applies to the displayed pushforward laws. | **verified (source proof)** |

The mathematical files have proof environments for every displayed theorem or
proposition in the main include graph. This does not turn the conventional
proofs into Lean formalizations. No row permits arbitrary noncompact fibres,
moving dimension, singular/matrix-field generality beyond stated assumptions,
PDE/OU/Brenier conclusions, or an NSR-S posterior claim.

## Coordinate and TV audit

1. Every manuscript use of `\longrightarrow_{\rm TV}` concerns the law on
   the coordinate displayed beside it: `X`, `X/sqrt(T_L)`, signed
   logarithmic/cumulative coordinates, or a coordinate jointly with
   `F/epsilon`. It is not automatically TV of the original posterior on a
   common untransformed physical space.
2. The Lean project name `physicalDensityTV` means one half of a real
   common-reference `L1` integral. It is not silently interchangeable with
   Mathlib signed-measure variation or a supremum-over-events TV metric.
3. The manuscript normalizers are normalized Gaussian-product evidence. The
   conditional integrations validate the `epsilon^d/sqrt(2 pi)` prefactors
   and the branch factors in (18), (55), and (58).

## Lean-interface audit (current files)

These commands were replayed from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R7SelectedRootDensityPartition20260923.lean
lake env lean Research/NoiseSelectedRectification/R7TaggedComplementMassTransport20260923.lean
lake env lean Research/NoiseSelectedRectification/R7SelectedRootTaggedCandidateDensity20260923.lean
lake env lean Research/NoiseSelectedRectification/R7TaggedTargetCommonReference20260923.lean
```

They all exit zero and report no `sorryAx`. Their exact scope is:

| Formal claim | Current disposition |
| --- | --- |
| Literal physical reference `volume.prod volume`: `physicalDensityTV(full posterior, selected-head candidate) = posterior(H^c)` and critical-successor decay | **verified (Lean)** in `R7SelectedRootDensityPartition20260923.lean`; this is the project-defined half-`L1` functional. |
| Full posterior after normal-skew and tagged square/sign map equals normalized tagged target `withDensity D` | **verified (Lean)** in `R7TaggedTargetCommonReference20260923.lean`. |
| Candidate tagged pushforward equals tagged-target conditioning on the strict head and has indicator density `Q` | **verified (Lean)** in `R7SelectedRootTaggedCandidateDensity20260923.lean`, under positive raw-head mass. |
| Tagged-head complement mass equals literal physical-head complement mass | **verified (Lean)** in `R7TaggedComplementMassTransport20260923.lean`. |
| Real-density `L1` partition identity for `D` and `Q` on the tagged natural reference, and convergence | **verified (Lean)** in `R7TaggedNaturalReferenceL1Partition20260923.lean`: both real densities are integrable and the project half-`L1` functional equals the physical omitted mass and decays on critical successors. |
| Identification of conventional manuscript coordinate-TV with `physicalDensityTV` | **open**; coordinate/reference spaces and definitions differ. |

## Release boundaries

The appendix metadata defects found in this audit have been corrected: it now
counts fourteen inputs, names the current 13,965-declaration replay, and uses
the intended `\emph` markup. Two subsequent `pdflatex` passes exit zero; the
clean 25-page A4 PDF has SHA-256
`645bed0ad30864c869f17227f39589e996965b3b6a06f1c2501a3927701936c6`.
The remaining release boundaries are exhaustive priority comparison,
provider-backed current journal/Q2 eligibility, publisher-format review, and
identification of conventional manuscript coordinate-TV with the formal
density functionals. No priority, Q2, or submission-readiness conclusion
follows from this audit.
