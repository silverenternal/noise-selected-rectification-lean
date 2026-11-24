# R4 Berglund--Gentz primary comparator audit

Status: **read primary comparator; R4 priority remains unverified.** This
audit records a recovered theorem-level source relevant to parameter-uniform
nonquadratic crossover asymptotics. It does not establish either inclusion of
R4 or R4 novelty.

## Recovered source

N. Berglund and B. Gentz, *The Eyring--Kramers law for potentials with
nonquadratic saddles*, *Markov Processes and Related Fields* **16** (2010),
549--598, HAL `hal-00294931v2`, arXiv `0807.1681`.

The HAL search API returned the main-file locator
`https://hal.science/hal-00294931/document`. Its download on 2026-09-14 was a
43-page PDF, identified by `pdfinfo` with the stated title/authors, and had
SHA-256

```text
a3ba16faa7e94dacd0789d3e32031cc40bec9b4f88db679f3d6fc34cfdead61a.
```

The read text comprises the abstract and printed pp. 13--25, in particular
Theorems 3.2, 4.2 and 4.4, their normal-form hypotheses, and equations
(3.10)--(3.19), (4.2)--(4.23).

## What the source proves

The paper studies overdamped diffusion in a confining potential and estimates
capacities and first-passage times, not a normalized static probability law.
Theorem 3.2 assumes a `C^5` potential with a quartic nonquadratic saddle
normal form and a unique gate between two open valleys. It gives a sharp
capacity asymptotic with a multiplicative remainder tending to one. Remark
3.4 explicitly records the corresponding even `2p` flat-direction extension.

For a parameter-dependent `C^5` symmetric pitchfork normal form, Theorem 4.2
(printed pp. 20--21) gives a capacity formula with explicit Bessel crossover
functions `Psi_+` and `Psi_-`, uniformly bounded on the nonnegative parameter
axis. Its parameter occurs as

```text
lambda_2 / (2 epsilon C_4)^(1/2),
```

and the displayed remainder is controlled by (4.13). On one side of the
bifurcation the gate contains two created saddles. Theorem 4.4 (printed
pp. 23--24) gives the longitudinal pitchfork analogue with two gates in
series and the same `epsilon^(1/2)` crossover scale.

## R4 comparison

| R4 component | Checked Berglund--Gentz result | Evidence-supported decision |
| --- | --- | --- |
| Parameter-uniform nonquadratic crossover | Theorems 4.2 and 4.4 give sharp uniform capacity formulas through a pitchfork bifurcation at a parameter scale `epsilon^(1/2)`. | Such crossover analysis is established prior methodology; R4 must not describe it as a new general mechanism. |
| More than one nearby critical object | Theorems 4.2 and 4.4 include two created saddles and their parallel/series capacity effects. | Multiple-object matching has a direct small-noise precedent. |
| R4 `m=n=1` scaling `tau=epsilon^(1/2) lambda` | The scale agrees numerically with the quartic pitchfork scale, but the source's phase, gate geometry, and capacity functional differ. | No direct instantiation or inclusion is established. |
| General R4 `m,n` and `epsilon^(1/(m+n))` scale | The read bifurcation theorems are quartic normal-form results; they do not state the two-root monomial family for arbitrary `m,n`. | Not directly included. |
| R4 evidence `integral rho exp(-x^(2m)(x-tau)^(2n)/(2 epsilon^2)) dx` | The source estimates capacities/mean first-passage times in a confining diffusion, under normal-form and gate hypotheses. | Different mathematical object; no direct inclusion claim. |
| Compact-parameter normalized total variation | No normalized static probability law or TV/Hellinger conclusion appears in the checked theorems. | Not supplied by this source. |
| R4 M1/T3 separated-root matching | The source matches bifurcation regimes through its capacity profiles, but no checked theorem gives R4's two-root constants or every-path original-variable expansion. | Not directly included. |

## Disposition

This source closes the previous `unread` status of the Berglund--Gentz lead.
It materially strengthens the prior-art warning for R4: parameter-uniform
nonquadratic small-noise crossover and multiple-saddle effects are already
established. It does not prove the R4 scalar evidence/TV theorem false or
subsumed. R4 remains `priority_unverified`, and neither firstness,
high-originality, nor submission-ready wording is licensed.
