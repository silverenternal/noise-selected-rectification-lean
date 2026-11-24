# R7 minimum-at-infinity primary-text screen

Status: **three primary texts read; no recovered theorem in this bounded
screen has the R7 minimum-at-infinity conclusion; priority remains
unverified.** This is a source screen, not an exhaustive search, a novelty
claim, or evidence that no such theorem exists.

## Exact comparison target

The target is the explicit family proved in
`manuscript/r2_beta_phase/log_tail_section.tex`:

```text
F_alpha(x,y) = exp(-x^2/2) (1+x^2)^alpha y,
P_{alpha,epsilon}(dx dy) proportional to
  exp(-F_alpha(x,y)^2/(2 epsilon^2)) phi(x) phi(y) dx dy.
```

Its zero fibre is the noncompact line `{(x,0): x in R}`.  The normal
coefficient is positive at every finite base point and tends to zero only as
`|x| -> infinity`.  In the critical case the claimed exact-family result has
an `epsilon log log(1/epsilon)` evidence scale and a normalized
total-variation limit after an explicit escaping-coordinate transform.  It
is not a claimed theorem for arbitrary noncompact fibres.

## Read primary texts

| Primary text and recovery | Checked theorem text | Hypotheses/conclusion actually read | R7 comparison |
| --- | --- | --- | --- |
| Pavel Ievlev, *Laplace Asymptotics near Stratified Minimum Sets*, arXiv:2608.02626v1 (2026), [versioned PDF](https://arxiv.org/pdf/2608.02626v1.pdf), SHA-256 `5f67a4cf946c9e4f2fcdf81e80d1829e483887d69127fbdef12ec82bd0789db7`, 59 PDF pages. Local retained copy: `/tmp/ievlev_primary_20260914_v2/pdfv1.body`. | PDF pp. 5--8, Assumptions 2.1 and 2.3; pp. 21--22, Theorem 3.23. | The setup explicitly assumes the minimum set `M={f=f_0}` is nonempty and **compact**.  Theorem 3.23 also assumes the finite-piece expansions (3.54), then makes a finite scalar assembly. | The compact-minimum hypothesis fails for R7's full zero line.  No checked theorem gives an escaping normalized law or total-variation conclusion.  This is theorem-level non-inclusion for the displayed compact global theorem, not a general literature conclusion. |
| R. N. Pederson, *Laplace's method for two parameters*, **Pacific J. Math.** 15 (1965), 585--599, DOI [10.2140/pjm.1965.15.585](https://doi.org/10.2140/pjm.1965.15.585), [publisher PDF](https://msp.org/pjm/1965/15-2/pjm-v15-n2-p19-s.pdf), SHA-256 `b8187b2a30158da87adaed2baf20780341e3f29ebbed4ff7d89672ecbc9aca87`, 15 PDF pages. | Printed pp. 586--588, hypotheses H1--H3 and Theorems 1--4. | The integral is `I(h,k)=integral_0^a f(t) exp[-h phi(t)+k psi(t)] dt`; all four results are local expansions at the fixed endpoint `t=0`, under asymptotic expansions of `phi`, `psi`, and `f` there and relations between `h,k -> infinity`. | This is a genuine primary multi-regime Laplace theorem, but its dominant point is a fixed compact endpoint.  It neither assumes nor derives a minimizer at infinity, a noncompact zero fibre, an escaping probability law, or a TV limit.  It is relevant adverse context for multi-scale regimes only. |
| Jan Kucera, *Multiple Laplace integral*, **Czechoslovak Math. J.** 18 (1968), 666--674, DOI [10.21136/cmj.1968.100863](https://doi.org/10.21136/cmj.1968.100863), [DML PDF](https://dml.cz/bitstream/handle/10338.dmlcz/100863/CzechMathJ_18-1968-4_9.pdf), SHA-256 `73e1ca8c8d88024446ad32ba5ffbaa6c9b38832b7a860e00e645099afeb58993`, 10 PDF pages. | Printed p. 666, introduction and Theorem A. | The paper defines a multiple complex Laplace transform and develops an `L^2` theory analogous to Fourier integrals.  Its displayed Theorem A is Fourier-transform unitarity on `L^2(R^n)`. | This is not a large-parameter Laplace-asymptotic theorem.  It was recovered because the broad metadata title is a lexical false positive and must not be cited as an R7 comparator. |

The Ievlev recovery and its full extracted theorem text were previously
recorded in `G1_IEVLEV_PRIMARY_RECOVERY_20260914.md` and
`R7_DIRECT_NONCOMPACT_LOGTAIL_COMPARATOR_20260914.md`.  This screen repeats
only the locators necessary for the minimum-at-infinity gate.

## Inclusion test

| Required R7 feature | Ievlev 2026 | Pederson 1965 | Kucera 1968 |
| --- | --- | --- | --- |
| Noncompact minimum/zero set | Excluded: compact `M` is explicit. | Absent: fixed endpoint `0` of `[0,a]`. | Not an asymptotic minimization problem. |
| Coercivity that degenerates only at infinity | Not supplied in checked compact setup. | Absent. | Not applicable. |
| Leading mass escaping to infinity | Not supplied by checked theorem. | Absent. | Not applicable. |
| Normalized probability conclusion | Not supplied by Theorem 3.23. | Scalar integral expansions only. | Transform-theoretic statement. |
| TV limit in an escape coordinate | Not supplied. | Not supplied. | Not supplied. |

Thus none of the read theorem texts subsumes the exact R7 target.  This
does **not** establish firstness: an unexamined result, an extension of one
of these results, or another literature line could still apply.

## Bounded discovery boundary and replay

On 2026-09-14, metadata searches were run for `Laplace asymptotics escaping
to infinity`, `Laplace method noncoercive`, `Laplace asymptotics unbounded
domain`, `minimizer at infinity`, and `Laplace asymptotics loss of
coercivity`.  Their retained JSON responses and SHA-256 values are:

| Endpoint family | Retained response | SHA-256 | Result relevant to this screen |
| --- | --- | --- | --- |
| OpenAlex | `/tmp/openalex_escape.json` | `bcf9f5f0dbeb30640bc0e882211e2a1f195a5cc1cf9ab2e5f97afc7290ab89d9` | Broad results dominated by PDE, physics, and unrelated asymptotics; no further readable R7-type theorem text recovered. |
| OpenAlex | `/tmp/openalex_noncoercive.json` | `0fd314a27bf6c6f245b803a46ab8801be14ed14de463ff34b53fe6e67559a615` | Empty result payload. |
| OpenAlex | `/tmp/openalex_unbounded_laplace.json` | `524c92a558a9cf271ce77c49dd00ce204e26f79835a7c76e5f9a568c7c6f5000` | Returned Ievlev plus stochastic/PDE material; no additional directly readable theorem was identified. |
| OpenAlex | `/tmp/openalex_minimizer_infinity.json` | `16426fd94de31cdbacec675377af8c75487e5e2059137048c091e4f0f40ac351` | Hits concern polynomial optimization rather than Laplace asymptotics. |
| Crossref | `/tmp/crossref_noncompact_escape.json` | `05deabfd77b758ff282a1b48305165abdc00708e69552f519b466ed2e3489980` | Broad lexical results, chiefly infinity-Laplace PDE and transforms. |
| Crossref | `/tmp/crossref_losscoercivity.json` | `f0e8ce72438adfa491f5bdce7cfda3b862dafa1c5d54fe46df0b27dba2714ac0` | Broad lexical results; no direct source recovered. |

These are discovery limits, not a search-exhaustion result.  They support
neither a priority claim nor a negative claim about the existence of a
minimum-at-infinity theorem.  The correct R7 state after this screen remains
**`priority_unverified`**.
