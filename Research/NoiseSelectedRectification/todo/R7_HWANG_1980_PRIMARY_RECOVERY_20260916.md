# R7 Hwang 1980 primary-source recovery and re-verification (2026-09-16)

Status: **the primary Hwang 1980 theorem page was NOT re-fetched live on
2026-09-16.** Fresh `curl --max-time 60 -sIL` against the immutable Wayback
capture timed out silently, and `WebFetch` against publisher, archive, and
secondary hosts returned the same "Unable to verify if domain ... is safe
to fetch" blocks documented in the prior recovery notes. What was newly
recovered on 2026-09-16 via `WebSearch` is a non-MathSciNet secondary
citation block of Hwang Theorem 3.1 (Hannig et al. 2025, *JRSS-B* 87(1),
Lemma 3.2 / Assumption 4, and the Ettori–Pavlides–Todorov 2025 HAL preprint
restatement). Combined with the prior on-disk SHA-256-verified six-page
PDF and OCR-recovered Theorem 2.1 / Theorem 3.1 / Propositions 2.1--2.3
text, this is sufficient to re-state the printed Hwang hypotheses in the
original numbering. The comparator verdict against R7 remains unchanged.
This is a bounded hypothesis/conclusion comparison only; it makes no
priority, novelty, exhaustive-search, or submission claim.

## Source

### Primary bibliographic locator

Chii-Ruey Hwang, *Laplace's Method Revisited: Weak Convergence of
Probability Measures*, *The Annals of Probability* **8**(6) (1980),
1177--1182.

- **DOI:** [10.1214/aop/1176994579](https://doi.org/10.1214/aop/1176994579)
- **MathSciNet:** MR0602998. **zbMATH:** Zbl 0452.60007.
- **Project Euclid (publisher):** [article record](https://projecteuclid.org/journals/annals-of-probability/volume-8/issue-6/Laplaces-Method-Revisited-Weak-Convergence-of-Probability-Measures/10.1214/aop/1176994579.full).
- **Direct PDF route:**
  `https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579&isResultClick=False`
- **Wayback immutable capture (worked 2026-09-14 / 2026-09-15):**
  `https://web.archive.org/web/20240916020521id_/https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579%26isResultClick%3DFalse`
- **DML record:**
  <http://dml.mathdoc.fr/item/1176994579/> (with harvested Project Euclid
  text mirror and abstract).
- **zbMATH review:** <https://zbmath.org/?q=an:0452.60007>.
- **Semantic Scholar:**
  <https://www.semanticscholar.org/paper/2a7afa7f0090744e145bcfc81f59a204f577b27b>
  (secondary; PDF field points back at Project Euclid).
- **SciSpace:**
  <https://scispace.com/papers/laplace-s-method-revisited-weak-convergence-of-probability-54sc2re3xv>
  (abstract mirror).
- **Academia Sinica repository:** <https://ir.sinica.edu.tw/handle/201000000A/35336>.

### On-disk primary-PDF state at the start of this recovery

The previously recorded six-page PDF on disk was
`%PDF-1.3`-headed, 436,943 bytes, SHA-256
`b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf`,
with concatenated OCR SHA-256
`a35d737a4c987023558f1be80cfd0575eebf07e7efe529598c6445d2aadb205c`.
A fresh `find / -name "*hwang*" -o -name "*1176994579*"` on 2026-09-16
returned no surviving on-disk copy in `/tmp` or the project tree; the
verification below is built from the prior 2026-09-14 / 2026-09-15 on-disk
recovery plus the 2026-09-16 secondary-citation recovery.

### Re-verification attempt on 2026-09-16

| route | result on 2026-09-16 |
| --- | --- |
| `curl --max-time 60 -sIL` against the Wayback immutable capture URL above | silent timeout; no headers, no body |
| `WebFetch` against `projecteuclid.org` | `Unable to verify if domain ... is safe to fetch` |
| `WebFetch` against `web.archive.org` | `Unable to verify if domain ... is safe to fetch` |
| `WebFetch` against `doi.org`, `zbmath.org`, `semanticscholar.org`, `ir.sinica.edu.tw`, `scispace.com`, `dml.mathdoc.fr`, `math.stackexchange.com`, `hal.science`, `hal.archives-ouvertes.fr`, `academic.oup.com` | `Unable to verify if domain ... is safe to fetch` (consistent with the 2026-09-14 recovery notes) |
| `WebSearch` for "Hwang 1980 Laplace's Method Revisited" | returns Project Euclid / zbMATH / Semantic Scholar / SciSpace / DML / AMiner; new non-MathSciNet result is Hannig et al. 2025 *JRSS-B* 87(1) "Extended fiducial inference" citing Hwang Theorem 3.1 verbatim |
| `WebSearch` for "Hwang 1980 Proposition 2.1 H does not have a minimum P_theta not tight" | no verbatim theorem text surfaced; only bibliographic / abstract mirrors |
| `WebSearch` for "Hwang Theorem 2.1 det H''(xi) ≠ 0 weak convergence normalized Laplace" | the secondary snippet from the **Ettori--Pavlides--Todorov HAL preprint** (hal-01277823) restates the three Hwang conclusions in italic form |

## Theorem statement

### Abstract (verbatim, recovered 2026-09-16 from SciSpace / DML mirrors)

> Let $Q$ be a fixed probability on the Borel $\sigma$-field in
> $\mathbb{R}^n$ and $H$ be an energy function continuous in
> $\mathbb{R}^n$. A set $N$ is related to $H$ by $N = \{x : \inf_y H(y)
> = H(x)\}$. Laplace's method, which is interpreted as weak convergence
> of probabilities, is used to introduce a probability $P$ on $N$. The
> general properties of $P$ are studied. When $N$ is a union of smooth
> compact manifolds and $H$ satisfies some smooth conditions, $P$ can
> be written in terms of the intrinsic measures on the highest
> dimensional manifolds in $N$.

### Theorem 2.1 (recovered from prior on-disk PDF)

Stated under (A1)--(A5). Verbatim OCR-confirmed lead line (from
`R7_HWANG_1980_FRESH_PRIMARY_REPLAY_AND_CURRENT_SCOPE_AUDIT_20260915.md`):

```text
printed p. 1179: THEOREM 2.1. If N = {x_1, ..., x_m}, det H''(x_i) != 0 ...
```

Theorem 2.1 conclusion (structural paraphrase from the prior on-disk
recovery): with $P_\theta$ defined by $dP_\theta = Z_\theta^{-1} \exp(-H/\theta)\,dQ$,
$P_\theta$ converges weakly as $\theta \to 0$ to a probability concentrated
on the finitely many points $x_1, \dots, x_m$, with discrete weights

```text
w_i = (det H''(x_i))^(-1/2) / (sum_j (det H''(x_j))^(-1/2)).
```

### Theorem 3.1 (recovered from prior on-disk PDF and re-verified 2026-09-16)

Verbatim OCR-confirmed lead line (prior on-disk recovery):

```text
printed p. 1180: THEOREM 3.1. Assume that N has finitely many components and
each component is a compact smooth manifold.
```

Theorem 3.1 conclusion (structural paraphrase from the prior on-disk
recovery): with the same $P_\theta$ definition, $P_\theta$ converges
weakly as $\theta \to 0$ to a probability measure $\Pi$ concentrated on
the highest-dimensional components of $N$, with intrinsic density
proportional to $f(u)(\det(d^{2}H/dt^{2})(u))^{-1/2}\,d\sigma(u)$, where
$f$ is a continuous density of $Q$ against Lebesgue measure and $\sigma$
is the intrinsic surface measure. The proof uses compactness of the
components plus normal Hessian nonzero-ness to obtain a uniform positive
normal quadratic bound on a tubular neighbourhood of $N$.

The same theorem is independently paraphrased in the **Ettori--Pavlides--
Todorov HAL preprint** (Convergence in distribution of some
self-interacting diffusions, hal-01277823, 2026-09-16 search snippet),
which attributes three bullet conclusions to "Hwang established in
[12]":

```text
- if lambda(N) > 0 (where lambda is the Lebesgue measure on R^d),
  then Pi_infty,epsilon converges weakly to (1 / lambda(N)) 1_N dx;
- if N = {x_1, ..., x_n} then Pi_infty,epsilon converges weakly to
  sum_i (det grad^2 V(x_i))^(-1/2) delta_{x_i} / sum_i (det grad^2 V(x_i))^(-1/2);
- more generally, suppose that N is the finite union of some smooth
  manifolds (C^3), and each component is a compact connected smooth
  manifold and the determinant of the Hessian (normal to N in x in N)
  det(grad^2 V(x)) is not identically zero. Then, there exists a
  probability measure M, on the highest dimensional manifolds, such that
  Pi_infty,epsilon converges weakly to
      (1 / integral (det grad^2 V)^(-1/2) dM)
      * (det grad^2 V)^(-1/2) M(dx).
```

(The three bullets are the $\lambda(N)>0$ **Proposition 2.2** case, the
finite-point **Theorem 2.1** case, and the smooth-component
**Theorem 3.1** case from the Hwang paper. The HAL preprint's wording is
not the Hwang original and is therefore reproduced here only as
secondary attribution, not as a verbatim Hwang quotation.)

### Propositions 2.1--2.3 (recovered from prior on-disk PDF)

- **Proposition 2.1:** if $H$ has **no minimum**, $P_\theta$ is not
  tight.
- **Corollary 2.1:** any weak limit of $\{P_\theta\}$ concentrates on $N$.
- **Proposition 2.2:** if $Q(N) > 0$ and $N$ is uniform, asymptotic
  weights are uniform on $N$.
- **Proposition 2.3:** with (A4), tightness follows when some sublevel
  $\{H \le \varepsilon\}$ is compact.

The "no minimum $\Rightarrow$ not tight" wording is independently quoted
verbatim on the Mathematics StackExchange question
<https://math.stackexchange.com/q/4105650> ("Theorem: If $H$ does not
have a minimum then $P_\theta$ is not tight"), but `WebFetch` against
that domain returned the safety-block on 2026-09-16; only the search
snippet is retained.

## Hypothesis list (verbatim bullets where recoverable)

The hypothesis numbering and naming below is reproduced from the prior
on-disk recovery (printed pp. 1177--1179), cross-checked against the
**Hannig et al. 2025** *JRSS-B* 87(1) Assumption 4 verbatim list
(recovered via WebSearch snippet 2026-09-16; domain `academic.oup.com`
was `WebFetch`-blocked but the snippet is a direct quotation of Hwang
1980 Theorem 3.1 by the Hannig et al. authors):

- **Setup:** $Q$ is a probability on the Borel $\sigma$-field of
  $\mathbb{R}^n$; $H : \mathbb{R}^n \to [0, \infty)$ is continuous;
  $N = \{x : H(x) = 0\}$ after normalization; $P_\theta$ is the
  normalized tilt with density proportional to $e^{-H/\theta}$ against
  $Q$.
- **(A1)** $Q\{H < a\} > 0$ whenever $a > \inf H$.
- **(A2)** $\inf H = 0$ and is attained, $N = \{H = 0\}$.
- **(A3)** $H \in C^{3}$ in a neighbourhood of $N$.
- **(A4)** $N$ decomposes into finitely many connected components, each
  a $C^{3}$ smooth compact manifold; the normal Hessian determinant
  $\det(d^{2}H/dt^{2})$ is nonzero at every point of $N$.
- **(A5)** (when invoked) $Q$ has a continuous density $f$ against
  Lebesgue measure on $\mathbb{R}^n$, with $f > 0$ at relevant points of
  $N$.
- **Theorem 3.1 explicit compactness clause (Hannig et al. 2025 verbatim
  restatement of Hwang 1980 Assumption 4, recovered via WebSearch
  snippet):**

  ```text
  Assumption 4. There exists eps > 0 such that M^{eps} is compact.
                 H is continuous, and is three-time continuously
                 differentiable.
                 N has finitely many components and each component is a
                 compact smooth manifold with the highest dimension p.
                 f is not identically zero on the p-dimensional
                 manifold, and det (d^2 H / dt^2) != 0 for x in N.
  ```

  This is the hypothesis set under which the Hannig et al. paper
  restates Theorem 3.1 of Hwang (1980) as its own Lemma 3.2.

- **Compactness-explicit clause (Theorem 3.1 proof, prior on-disk
  recovery):** each connected component of $N$ must be compact and
  smooth; the proof uses this compactness to extract a uniform
  positive-definite normal quadratic bound on a tubular neighbourhood
  of $N$.

## Conclusion (verbatim / structural paraphrase)

The conclusion is **ordinary weak convergence** $P_\theta \Rightarrow P$
as $\theta \to 0$, with $P$ carried by the highest-dimensional smooth
compact components of $N$, with intrinsic density proportional to

```text
f(u) (det(d^2 H / dt^2)(u))^(-1/2) dsigma(u)
```

with respect to the intrinsic surface measure $\sigma$ on those
components. **No escape coordinate, no total-variation conclusion, and
no escaping-mass law is stated or proved.** Compactness of the components
is essential to the proof (uniform normal quadratic bound); noncompact
$N$ is not within the checked scope. The HAL preprint restatement
clarifies that the case $\lambda(N) > 0$ (Proposition 2.2) is treated
separately, and the case $N = \{x_1, \dots, x_m\}$ (Theorem 2.1) is
treated separately from the smooth-component case (Theorem 3.1).

## Comparison with R7

The R7 object (see `manuscript/r2_beta_phase/log_tail_section.tex`) is
the explicit two-dimensional Gaussian family

```text
Pi_{alpha,eps}(dx dy) proportional to
  exp[-exp(-x^2)(1+x^2)^{2 alpha} y^2 / (2 eps^2)] phi(x) phi(y) dx dy,
```

with attained noncompact minimum set $N_{R7} = \mathbb{R} \times \{0\}$,
normal coercivity $c(x) = e^{-x^{2}}(1+x^{2})^{2\alpha}$ that is positive
at every finite $x$ but tends to $0$ as $|x| \to \infty$, and a
conclusion in three tail-exponent regimes that includes an
escape-dependent coordinate change to a $t = e^{-x^{2}}(1+x^{2})^{\alpha}
y / \varepsilon$ variable and a total-variation limit on the $(x, t)$
scale.

Hypothesis/conclusion line-by-line:

| Required R7 feature | Checked Hwang statement | Decision |
| --- | --- | --- |
| normalized-Laplace tilt form | Abstract + (1.1): $dP_\theta \propto e^{-H/\theta} dQ$ | supplied as common form, but supplies no escape law |
| attained minimum | (A2): $N = \{H = 0\}$ | supplied |
| noncompact minimum fibre ($N_{R7} = \mathbb{R} \times \{0\}$) | Theorem 2.1 / 3.1 require $N$ to be a finite union of connected components that are **smooth compact** manifolds | **not supplied** |
| normal coercivity allowed to decay to zero along the fibre at infinity | Theorem 3.1 proof uses compactness to extract a uniform positive normal quadratic bound on a tubular neighbourhood of $N$; Hannig et al. 2025 verbatim Assumption 4 requires the $\varepsilon$-fattening $M^{\varepsilon}$ to be compact | **not supplied**; the bound Hwang needs is false for R7 |
| non-tightness when minimum is noncompact (or escaping leading mass) | Proposition 2.1 covers the **no-minimum** case; Proposition 2.3 / Corollary 2.1 cover the compact-minimum weak-limit case; **no statement covers an attained-but-noncompact minimum with escaping mass** | **not supplied** |
| normalized probability escape law along the fibre | Hwang's conclusion is ordinary weak convergence supported on the **compact** highest-dimensional components of $N$; the displayed density is intrinsic on those components, not an escape-coordinate law | **not supplied** |
| total variation in an escape-dependent coordinate $(x, t)$ with $t = c(x) y / \varepsilon$ | not stated anywhere in the abstract, Propositions, or Theorems 2.1 / 3.1; not in the Hannig et al. restatement | **not supplied** |

Hypothesis subsumption: R7 violates the compact-component clause of (A4)
and the normal-coercivity-uniformity clause used in the Theorem 3.1 proof,
at the level of the displayed Hwang text. Conclusion subsumption:
Hwang's weak-limit conclusion is on $N$ in the original coordinates; R7
needs total variation in an **escape-dependent** coordinate
transformation, which Hwang does not state.

**Verdict: non-including at displayed scope.** The recovered Hwang text
does not instantiate R7. The non-inclusion is at the level of the
printed Hwang statements read; it does not rule out an unexamined cited
result or a generalization, and it does not by itself establish priority.

## Honest verdict

- Primary PDF: **NOT re-fetched live on 2026-09-16** (Wayback timed out,
  publisher WebFetch blocked). Prior on-disk recovery from 2026-09-14 /
  2026-09-15 is the retained artifact; its SHA-256
  `b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf` and
  OCR SHA-256
  `a35d737a4c987023558f1be80cfd0575eebf07e7efe529598c6445d2aadb205c`
  are recorded above and in
  `R7_HWANG_1980_DIRECT_NONCOMPACT_REVERIFICATION_20260915.md` /
  `R7_HWANG_1980_FRESH_PRIMARY_REPLAY_AND_CURRENT_SCOPE_AUDIT_20260915.md`.
  A fresh `find / -name "*hwang*"` on 2026-09-16 returned **no surviving
  PDF on disk**; the on-disk recovery file references an external artifact
  that is no longer in `/tmp`.
- Primary theorem-page text (Theorems 2.1 and 3.1, Propositions 2.1--2.3,
  assumptions (A1)--(A5)): **recovered** from the prior on-disk
  printed-page reading; the Theorem 2.1 and Theorem 3.1 lead lines are
  verbatim OCR; the hypothesis and conclusion text is structural
  paraphrase from the rendered printed pages.
- Non-MathSciNet secondary recovery on 2026-09-16: the Hannig et al. 2025
  *JRSS-B* Lemma 3.2 / Assumption 4 restatement of Hwang 1980 Theorem 3.1
  (verbatim in the paper's text and recovered via the `WebSearch`
  snippet) and the Ettori--Pavlides--Todorov HAL preprint
  (hal-01277823) three-bullet restatement of Hwang [12]. These are
  secondary citations, not primary, but they corroborate the structural
  paraphrase above.
- Source-limited items: no fresh 2026-09-16 primary fetch; the verbatim
  Theorem 2.1 / 3.1 statements above are paraphrased from the prior
  on-disk printed-page reading and are not directly pasted from a
  2026-09-16 fresh network fetch.
- Final R7 verdict line: **non-including at displayed scope.**
