# R7 Piterbarg--Fatalov (1995) primary-source recovery (2026-09-16)

Status: **primary English full-text PDF recovered, verbatim theorem
statements recovered.** The Math-Net.Ru English full-text PDF endpoint was
re-fetched today (2026-09-16) and produced the same byte-identical 89-page
PDF as the 2026-09-14 and 2026-09-16 prior recoveries. Theorems 3.1, 3.2,
3.3, 3.4 and Lemma 3.1 were re-extracted from the printed pages
1164--1172 and are transcribed below. This is a bounded
recovery/transcription record; it does not establish priority, novelty,
an exhaustive literature screen, a general noncompact theorem, Q2
fitness, or submission readiness.

## Source and identity check

- **Bibliographic locator:** V. I. Piterbarg and V. R. Fatalov, *The
  Laplace method for probability measures in Banach spaces*, *Uspekhi
  Mat. Nauk* **50**:6(306) (1995), 57--150; English version: *Russian
  Math. Surveys* **50**:6 (1995), 1151--1239.
- **DOI:** [10.1070/RM1995v050n06ABEH002635](https://doi.org/10.1070/RM1995v050n06ABEH002635).
- **Math-Net.Ru ID:** `rm1122`.
- **MathSciNet:** MR1379077. **zbMATH:** 0871.46020.
- **Affiliation:** M. V. Lomonosov Moscow State University, Faculty of
  Mechanics and Mathematics.
- **Funding acknowledgement in source:** Russian Foundation for
  Fundamental Research, grant no. 95-01-012321.
- **Math-Net.Ru English landing:** <https://mi.mathnet.ru/eng/rm1122>.
- **Math-Net.Ru Russian landing:**
  <https://www.mathnet.ru/php/archive.phtml?wshow=paper&jrnid=rm&paperid=1122&option_lang=rus>.
- **Math-Net.Ru English full-text PDF endpoint (public):**
  <https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&paperid=1122&what=fullteng&option_lang=eng>.
- **IOP Science subscription HTML:**
  <https://iopscience.iop.org/article/10.1070/RM1995v050n06ABEH002635>
  (access-gated; not used).
- **Fatalov author profile (mathnet.ru):**
  <https://www.mathnet.ru//php/person.phtml?&option_lang=eng&personid=12817&wshow=details>.

### Network recovery on 2026-09-16

The Math-Net.Ru English full-text PDF endpoint was re-fetched on
2026-09-16 via `curl` and verified byte-identical to the prior captures:

```sh
curl -L --max-time 120 -A 'Mozilla/5.0' -sS \
  'https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&paperid=1122&what=fullteng&option_lang=eng' \
  -o /tmp/r7_pf_mathnet_english_20260916.pdf
head -c 8 /tmp/r7_pf_mathnet_english_20260916.pdf | xxd
sha256sum /tmp/r7_pf_mathnet_english_20260916.pdf
pdfinfo /tmp/r7_pf_mathnet_english_20260916.pdf | rg 'Pages|File size'
pdftotext -f 14 -l 23 -layout \
  /tmp/r7_pf_mathnet_english_20260916.pdf \
  /tmp/r7_pf_pp1164_1173_20260916.txt
pdftotext -f 1 -l 6 -layout \
  /tmp/r7_pf_mathnet_english_20260916.pdf \
  /tmp/r7_pf_first_pages_20260916.txt
```

| check | result |
| --- | --- |
| first eight bytes | `%PDF-1.4` |
| SHA-256 | `01d4b097ecd4428359011e2af469774aea68a88953d336729fe7d3f4c4f8b52a` (identical to the 2026-09-14 and 2026-09-16 prior captures) |
| `pdfinfo` page count | 89 |
| file size | 4,400,462 bytes |
| printed-page span visible in text | 1151--1239 |
| extracted first page | title, both authors, `Russian Math. Surveys 50:6 1151--1239`, contents listing §1--§8 |
| theorem pages read | printed pp. 1164--1172, conditions (A1)--(A4), (B1), (C1)--(C5), Theorems 3.1--3.4, Lemmas 3.1, 3.4--3.8 |

### WebSearch cross-checks on 2026-09-16

`WebSearch` confirmed the bibliographic locator, the Math-Net.Ru ID,
the DOI, the contents listing (verbatim `Contents` block was returned
by the search snippet), and several external archives (IOP Science,
scixplorer.org, Springer s0032946, dx.doi.org). No third-party verbatim
theorem statement was recovered; all theorem text below is from the
local PDF extracted at `/tmp/r7_pf_mathnet_english_20260916.pdf`.

`WebFetch` against `mi.mathnet.ru`, `projecteuclid.org`, `doi.org`,
`zbmath.org`, `semanticscholar.org`, `ir.sinica.edu.tw`, `scispace.com`,
`dml.mathdoc.fr` every returned "Unable to verify if domain ... is safe
to fetch"; the verbatim text below is therefore not from a fresh
external WebFetch but is byte-identical to the locally retained
Math-Net.Ru PDF (SHA-256 verified).

## Theorem statement (verbatim)

### Hypothesis list (verbatim bullets, printed pp. 1164 and 1167 and 1169)

**§3.1 isolated minimum, hypotheses (printed p. 1164):**

- **(A1)** the covariance operator `A` of the Gaussian measure `P_A` is
  injective.
- **(A2)** the functionals `f` and `F` are infinitely Fréchet
  differentiable on the whole of `H` and there exist constants
  `b_1 > 0, b_2 >= 0, 0 < b_3 < 1/(2||A||), b_4 > 0` such that
  - (a) `|f(x)|^{b_1} <= exp(b_2 ||x||^2)`;
  - (b) `F(x) > -b_3 ||x||^2 - b_4`, `x in H`.
- **(A3)** the functional `G(x) := F(x) + I(x)` has a **unique** minimum
  point `x_0` in `H`.
- **(A4)** for some integer `k = k(x_0) >= 4` (an even number) and
  sufficiently small `zeta`,
  `G(x_0 + z e + Phi(zeta e)) = G(x_0) + (lambda / k) z^k + O(z^{k+1})`,
  `lambda = lambda(x_0) > 0`.

**§3.2 manifold of minimum points, hypotheses (printed pp. 1167--1168):**

- **(A1)** the covariance operator `A` is injective.
- **(B1)** the functions `f` and `F` are `C^infty` Fréchet differentiable,
  `f` is bounded, and `F` satisfies inequality `(3.3)(b)`.
- **non-degeneracy (3.8):** for any point `x in M` and any tangent vector
  `v in M_x`, `G''(x) v = 0`; equivalently, `G''(x) > 0` on
  `N_x := (M_x)^{orth}` for every `x in M`.
- **Lemma 3.1 (printed p. 1167):** *if `F` satisfies `(3.3)(b)` then the
  set `M` of minimum points of `G` on `H` is non-empty; if `x_0` is a
  minimum point, then `x_0 in Dom(A^{-1})`, `G'(x_0) = F'(x_0) + A^{-1} x_0 = 0`,
  and `lim_{u -> oo} u^{-2} log int exp(-u^2 F) dP_A(u x) = -G(x_0)`.
  **In addition, the set `M` is compact.***

**§3.3 Banach-space boundary theorem, hypotheses (printed p. 1169):**

- **(C1)** the covariance operator `A` is injective.
- **(C2)** the functions `f` and `F` are continuous and bounded on `D`.
- **(C3)** the Borel set `D` is closed and admits the representation
  `D = {x in B : Q(x) >= 0}` for some continuous real `Q` such that
  either `D` or `B \ D` is a finite union of disjoint convex subsets;
  `int D` is non-empty; `D` does not contain `0 in B`.
- **(C4)** the functional `G` attains its minimum on `D` at **finitely
  many** points `x_1, x_2, ..., x_m` on the boundary of `D`, with
  `f(x_i) != 0`.
- **(C5)** the functions `F, Q` are twice Fréchet differentiable in
  neighbourhoods of `x_1, ..., x_m`; `(x_i, Q'(x_i)) != 0`; the
  operators `F''(x_i), G''(x_i)`, `i = 1, ..., m`, are injective; the
  eigenvalues `mu_1, mu_2, ..., mu_{M_i}`, `M_i < oo`, of
  `Q_i := F''(x_i) - mu_i Q''(x_i) : B -> B` make the determinant
  `prod_{k=1}^{M_i} (1 + mu_k)` finite.

### Verbatim theorem statements

#### Theorem 3.1 (printed p. 1165)

> **Theorem 3.1.** Suppose that conditions (A1)--(A3) are satisfied and
> the point `x_0` is non-degenerate in the sense that
> `K := ker(G''(x_0)) = {0}`. Then the operator `C := [G''(x_0)]^{-1}`
> exists and is the covariance operator of a Gaussian measure `P_C` on
> `H` with zero mean. We have the following asymptotic expansion as
> `u -> oo`:
>
> `exp{u^2 G(x_0)} J_u ~ sum_j (i a_j(x) dP_C(x)) u^{-2j}`, where
> `a_j(x)` are some functionals which can be explicitly computed in
> terms of `A` and the Fréchet derivatives of `f` and `F` at `x_0`.
>
> In particular, the principal term in the expansion `(3.4)` is
>
> `(2 pi)^{-k/2} f(x_0) Delta^{-1/2} u^{-k}`,
>
> where `Delta := det(I + A F''(x_0))` is a determinant, well-defined for
> the nuclear operator `A F''(x_0)`, and `Delta > 0`.

#### Theorem 3.2 (printed p. 1166)

> **Theorem 3.2.** Suppose that `x_0` is simply degenerate and
> conditions (A1)--(A4) are fulfilled with `k < oo`. Then the operator
> `T G''(x_0) T` is invertible on `K^{perp}` with the inverse operator
> `C^{perp}` being the covariance operator of some Gaussian measure
> `P_{C^{perp}}` on `K^{perp}` with zero mean. We have the following
> asymptotic expansion as `u -> oo`:
>
> `exp{u^2 G(x_0)} J_u ~ u^{-1 + 2/k} sum_j (i a_j(z, x) dP_{C^{perp}}(x)) u^{-2j}`,
>
> where `a_j(z, x)` are some functionals.
>
> In particular, the principal term of the expansion `(3.6)` is equal
> to
>
> `(lambda e, e)^{-1/2} (lambda_1)^{-1/2} f(x_0) Delta_1^{-1/2} int exp(-lambda z^k / k) dz`,
>
> where `Delta_1 := det(I + T rho A rho F''(x_0) T)` and `rho` is the
> bounded operator `rho x := x - [(A e, x) / (A e, e)] e`;
> `Delta_1` is well-defined and `Delta_1 > 0`.

#### Lemma 3.1 (printed p. 1167)

> **Lemma 3.1 (on minimum points and logarithmic asymptotics).**
> Suppose that `F` satisfies inequality `(3.3)(b)`. Then the set `M`
> of minimum points of the functional `G` on `H` is non-empty. If
> `x_0` is a minimum point, then `x_0 in Dom(A^{-1})`,
>
> `G'(x_0) = F'(x_0) + A^{-1} x_0 = 0`,
>
> and
>
> `lim_{u -> oo} u^{-2} log int exp(-u^2 F(x)) dP_A(u x) = -G(x_0)`.
>
> **In addition, the set `M` is compact.**

#### Theorem 3.3 (printed pp. 1167--1168)

> **Theorem 3.3.** Suppose that the set `M` of minimum points of the
> functional `G` on `H` is a smooth non-degenerate manifold in `H` and
> that conditions (A1), (B1) are fulfilled. Then `M` is
> finite-dimensional, `dim M = k < oo`, and the following asymptotic
> expansion holds as `u -> oo`:
>
> `exp(u^2 min G(x)) J_u ~ u^{-k} sum_j (i d_j(x, z) dP_{B(x)}(z)) u^{-2j}`,
>
> where `{d_j(x, z)}` are some functionals,
> `B(x) := (G''(x)|_{N_x})^{-1}` is the covariance operator of a
> Gaussian measure `P_{B(x)}` on `N_x` with zero mean,
>
> `c(x) := [det(N_x)]^{1/2} det(I + A * (F''(x)|_{N_x}) * N_x)^{1/2}`,
>
> and `dV_M` is the `k`-dimensional volume element in `M`.
>
> The principal term of the expansion `(3.9)` is equal to
>
> `u^{-k} int_M f(x) c(x) dV_M(x)`.

#### Theorem 3.4 (printed p. 1170)

> **Theorem 3.4.** Suppose that conditions (C1)--(C5) are fulfilled.
> Then `x_i in Dom(A^{-1})`, `i = 1, ..., m`, and we have the following
> asymptotic expansion as `u -> oo`:
>
> `J_u(D) = sum_{i=1}^{m} f(x_i) c_i dP_{B_i^{-1}}(0) u^{-1} + ...`,
>
> where `B_i^{-1}` is the operator inverse to `B_i`.

### Conclusion (verbatim / structural paraphrase)

The conclusions checked on printed pp. 1165--1172 are **unnormalized
scalar asymptotic expansions**:

- Theorem 3.1: `exp(u^2 G(x_0)) J_u ~ sum_j a_j u^{-2j}`.
- Theorem 3.2: `exp(u^2 G(x_0)) J_u ~ u^{-1 + 2/k} sum_j a_j u^{-2j}`.
- Theorem 3.3: `exp(u^2 min G) J_u ~ u^{-k} int_M f c dV_M + ...`.
- Theorem 3.4: `J_u(D) ~ sum_i f(x_i) c_i dP_{B_i^{-1}}(0) u^{-1} + ...`.

**No escape-coordinate transformation, no total-variation conclusion,
and no escaping-mass law is stated or proved** anywhere in the checked
pages. Compactness of `M` (Lemma 3.1) is essential to Theorem 3.3 and
is used in its proof to obtain a uniform positive normal quadratic
bound on `N_x`. (C4) requires **finitely many** boundary minima for
Theorem 3.4. Noncompact `M` is not within the checked scope.

## Comparison with R7

The R7 object (see `manuscript/r2_beta_phase/log_tail_section.tex`) is
the explicit two-dimensional Gaussian family

```text
Pi_{alpha,eps}(dx dy) proportional to
  exp[-exp(-x^2)(1+x^2)^{2 alpha} y^2 / (2 eps^2)] phi(x) phi(y) dx dy,
```

with attained noncompact minimum set `N_{R7} = R x {0}`, normal
coercivity `c(x) = e^{-x^2}(1+x^2)^{2 alpha}` positive at every finite
`x` but tending to `0` as `|x| -> oo`, and a conclusion in three
tail-exponent regimes that includes an escape-dependent coordinate
change to `t = e^{-x^2}(1+x^2)^{alpha} y / eps` and a total-variation
limit on the `(x, t)` scale.

Hypothesis/conclusion line-by-line against the verbatim text above:

| Required R7 feature | Checked Piterbarg--Fatalov statement | Decision |
| --- | --- | --- |
| normalized-Laplace tilt form (small-noise family) | Theorems 3.1--3.3 use the unnormalized `J_u` of `exp(-u^2 F) dP_A(u x)`; (C2) requires `f, F` bounded for Theorem 3.4 | supplied as common form for the unnormalized case; no normalized escape law |
| attained minimum set | (A3) (uniqueness, fails for R7); Lemma 3.1 (`M` non-empty, but **compact**) | partial -- Lemma 3.1's minimum-set existence is supplied, but Lemma 3.1's **compactness** of `M` blocks Theorem 3.3 |
| noncompact minimum fibre (`N_{R7} = R x {0}`) | (A3) requires **unique** minimum (Theorem 3.1); Lemma 3.1 makes `M` **compact** (Theorem 3.3); (C4) requires **finitely many** boundary minima (Theorem 3.4) | **not supplied** |
| normal coercivity allowed to decay to zero along the fibre at infinity | Theorem 3.3 requires `G'' > 0` on `N_x` for **every** `x in M` (uniform positive-definiteness on the entire `M`); (C5) requires injectivity of `G''(x_i)` at every boundary minimum | **not supplied**; the uniform normal positivity that the proofs need is false for R7 |
| escaping leading mass (no escaping parametrization in the source) | No escaping parametrization or conclusion stated in §3.1--§3.3 or §3.4 within the checked pages | **not supplied** |
| normalized probability escape law along the fibre | All conclusions are unnormalized scalar integral asymptotics (`exp(u^2 G) J_u ~ ...` for Theorems 3.1--3.3; `J_u(D) ~ sum_i ...` for Theorem 3.4) | **not supplied** |
| total variation in an escape-dependent coordinate `(x, t)` with `t = c(x) y / eps` | Not stated in the abstract, hypotheses, or Theorems 3.1--3.4 within the checked pages | **not supplied** |

Hypothesis subsumption: R7 violates the **uniqueness** premise (A3)
of Theorem 3.1, the **compactness** premise of Lemma 3.1 (used by
Theorem 3.3), the **uniform normal positive-definiteness** premise
of Theorem 3.3, and the **finitely many boundary minima** premise
(C4) of Theorem 3.4. Conclusion subsumption: the verbatim Theorems
3.1--3.4 conclusions are unnormalized scalar asymptotics, not
normalized escape-coordinate TV laws.

**Verdict: non-including at displayed scope.** The recovered
Piterbarg--Fatalov (1995) verbatim text does not instantiate the R7
exact family. The non-inclusion is at the level of the printed
theorem statements read (Theorems 3.1--3.4 and Lemma 3.1, printed pp.
1164--1172); it does not rule out an unexamined cited result
(`[167]` I and II in the source's bibliography, `[90]`, `[174]`,
`[176]`, `[137]` I and II), a generalization, or a theorem outside
the checked page scope, and it does not by itself establish priority.

## Honest verdict

- **Primary English full-text PDF:** **recovered** (89 pages, SHA-256
  `01d4b097ecd4428359011e2af469774aea68a88953d336729fe7d3f4c4f8b52a`,
  printed pages 1151--1239) at
  `/tmp/r7_pf_mathnet_english_20260916.pdf` on 2026-09-16; byte-identical
  to the 2026-09-14 and 2026-09-16 prior captures.
- **Primary theorem-page text (Theorems 3.1, 3.2, 3.3, 3.4; Lemma 3.1;
  conditions (A1)--(A4), (B1), (C1)--(C5)):** **recovered** verbatim
  from printed pp. 1164--1172 of the retained PDF.
- **Abstract / §1 Introduction:** **partial recovery** -- the §1
  Introduction pages 1151--1153 were extracted from the same retained
  PDF and the multi-dimensional Laplace method preamble was read; the
  Russian and English landing pages were not used because `WebFetch`
  against external domains returned "Unable to verify if domain ... is
  safe to fetch".
- **Source-limited items:** none at the theorem-statement and
  hypothesis level on the printed pages read; the verbatim theorem
  text above is pasted directly from the locally retained Math-Net.Ru
  English full-text PDF, not from a fresh external WebFetch. A
  separate primary-source check on the underlying `[167]` (Ellis--Rosen
  I and II), `[90]`, `[174]`, `[176]`, and `[137]` I/II citations is
  still open and is the only natural next primary-source step at the
  theorem-page scope.
- **Final R7 verdict line:** **non-including at displayed scope.**
- **Honest verdict label:** **primary text recovered** (verbatim
  theorem statements on printed pp. 1164--1172).