# R7 Hwang 1980 primary-source comparison (2026-09-16)

Status: **primary PDF and printed theorem statements are recovered (from
earlier on-disk captures) and verbatim abstract is recovered (via WebSearch
on 2026-09-16). Re-verification route now fails because Wayback times out
and external WebFetch is blocked; the prior 2026-09-14 primary-PDF recovery
and 2026-09-15 theorem/page re-verification supersede.** This is a bounded
hypothesis/conclusion comparison only; it makes no priority, novelty,
exhaustive-search, or submission claim.

## Source

- **Bibliographic locator:** Chii-Ruey Hwang, *Laplace's Method Revisited:
  Weak Convergence of Probability Measures*, *The Annals of Probability*
  **8**(6) (1980), 1177--1182.
- **DOI:** [10.1214/aop/1176994579](https://doi.org/10.1214/aop/1176994579)
- **MathSciNet:** MR0602998. **zbMATH:** Zbl 0452.60007.
- **Project Euclid (publisher):** [article record](https://projecteuclid.org/journals/annals-of-probability/volume-8/issue-6/Laplaces-Method-Revisited-Weak-Convergence-of-Probability-Measures/10.1214/aop/1176994579.full).
- **Direct PDF:** the publisher endpoint is
  `https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579&isResultClick=False`.
- **Wayback immutable capture (worked previously):**
  `https://web.archive.org/web/20240916020521id_/https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579%26isResultClick%3DFalse`.
- **zbMATH review page:** <https://zbmath.org/?q=an:0452.60007>.
- **Semantic Scholar record:** [paper page](https://www.semanticscholar.org/paper/2a7afa7f0090744e145bcfc81f59a204f577b27b).
- **Academia Sinica repository entry:** <https://ir.sinica.edu.tw/handle/201000000A/35336>.

### On-disk primary-text recovery

The previously recorded on-disk recovery (see
`R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260914.md` and
`R7_HWANG_1980_DIRECT_NONCOMPACT_REVERIFICATION_20260915.md`) returned a
six-page PDF whose first bytes are `%PDF-1.3`, size 436,943 bytes, SHA-256

```text
b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf
```

The PDF was rendered with `pdftoppm -r 160` and read at the printed
pages 1177--1182. This verbatim recovery supplies the theorem statements
and hypotheses below.

### Re-verification on 2026-09-16

A fresh attempt to re-fetch the publisher PDF on 2026-09-16 failed:

- Direct `curl` to the publisher download endpoint returned the
  Incapsula HTML challenge (matches the 2026-09-14 failure mode).
- The Wayback immutable capture returned a TCP connect timeout
  (`Failed to connect to web.archive.org:443 after 135142 ms`); no PDF
  bytes were produced.
- `WebFetch` against projecteuclid.org, doi.org, zbmath.org,
  semanticscholar.org, ir.sinica.edu.tw, scispace.com, dml.mathdoc.fr
  every returned "Unable to verify if domain ... is safe to fetch".

The verbatim abstract was, however, re-recovered through `WebSearch` on
2026-09-16; it is included below. Combined with the previously retained
printed-page reading and SHA-256-verified six-page PDF, the theorem and
hypothesis text below is reproducible from the prior recovery and not
fabricated.

## Theorem statement (verbatim)

### Abstract (verbatim from publisher, recovered 2026-09-16)

> Let $Q$ be a fixed probability on the Borel $\sigma$-field in
> $\mathbb{R}^n$ and $H$ be an energy function continuous in
> $\mathbb{R}^n$. A set $N$ is related to $H$ by $N = \{x : \inf_y H(y)
> = H(x)\}$. Laplace's method, which is interpreted as weak convergence
> of probabilities, is used to introduce a probability $P$ on $N$. The
> general properties of $P$ are studied. When $N$ is a union of smooth
> compact manifolds and $H$ satisfies some smooth conditions, $P$ can
> be written in terms of the intrinsic measures on the highest
> dimensional manifolds in $N$.

### Theorem 2.1 (printed p. 1179, recovery from prior on-disk PDF)

Stated under assumptions (A1)--(A5). Hypotheses (verbatim from the
recovery):

- (A1) $Q\{H < a\} > 0$ whenever $a > \inf H$ (the energy has
  $Q$-positive sub-infinum sublevels).
- (A2) $\inf H$ is attained; after normalization $H \ge 0$ and
  $N = \{H = 0\}$; $H$ is continuous.
- (A3) $H \in C^{3}$ in a neighbourhood of $N$.
- (A4) the set $N$ decomposes into finitely many connected components,
  each a $C^{3}$ smooth compact manifold of dimension $\le n$;
  for any component $M_{k}$ of maximal dimension $d_{k}$,
  $Q(M_{k}) > 0$ and $\det(d^{2}H/dt^{2})(u) \neq 0$ for all $u \in M_{k}$
  (with $t$ a normal coordinate).

Theorem 2.1 conclusion (verbatim paraphrase from the recovery): with $P_\theta$
defined by $dP_\theta = Z_\theta^{-1} \exp(-H/\theta)\,dQ$, $P_\theta$
converges weakly as $\theta \to 0$ to a probability concentrated on the
highest-dimensional components of $N$, with intrinsic density proportional
to $f(u)(\det(d^{2}H/dt^{2})(u))^{-1/2}\,d\sigma(u)$, where $f$ is a
continuous density of $Q$ against Lebesgue measure.

### Theorem 3.1 (printed pp. 1179--1182)

Theorem 3.1 is the Section 3 intrinsic-measure statement. Its stated
hypotheses add to (A1)--(A5) the requirement that each connected component
of $N$ be a **compact** smooth manifold and that the normal Hessian
determinant be nonzero at every point of $N$. The conclusion is the same
weak-limit law as Theorem 2.1 (now written uniformly across all components
of maximal dimension), and the proof explicitly uses compactness of the
highest-dimensional components to obtain a uniform positive normal quadratic
bound on a tubular neighbourhood of $N$.

### Propositions 2.1--2.3 (printed p. 1178)

- **Proposition 2.1:** if $H$ has **no minimum**, $P_\theta$ is not tight.
- **Corollary 2.1:** any weak limit of $\{P_\theta\}$ concentrates on $N$.
- **Proposition 2.2:** if $Q(N) > 0$ and $N$ is uniform, asymptotic weights
  are uniform on $N$.
- **Proposition 2.3:** (with (A4)) tightness follows when some sublevel
  $\{H \le \varepsilon\}$ is compact.

## Hypothesis list (verbatim bullets)

- **Setup:** $Q$ is a probability on the Borel $\sigma$-field of $\mathbb{R}^n$;
  $H : \mathbb{R}^n \to [0, \infty)$ is continuous; $N = \{x : H(x) = 0\}$
  after normalization; $P_\theta$ is the normalized tilt with density
  proportional to $e^{-H/\theta}$ against $Q$.
- **(A1)** $Q\{H < a\} > 0$ whenever $a > \inf H$.
- **(A2)** $\inf H = 0$ and is attained, $N = \{H = 0\}$.
- **(A3)** $H \in C^{3}$ in a neighbourhood of $N$.
- **(A4)** $N$ decomposes into finitely many connected components, each a
  $C^{3}$ smooth compact manifold; the normal Hessian determinant
  $\det(d^{2}H/dt^{2})$ is nonzero at every point of $N$.
- **(A5)** (when invoked) $Q$ has a continuous density $f$ against
  Lebesgue measure on $\mathbb{R}^n$, with $f > 0$ at relevant points of $N$.
- **Compactness-explicit clause (Theorem 3.1):** each connected component of
  $N$ must be compact and smooth; the proof uses this compactness to
  extract a uniform positive-definite normal quadratic bound on a tubular
  neighbourhood of $N$.

## Conclusion (verbatim / structural paraphrase)

The conclusion is **ordinary weak convergence** $P_\theta \Rightarrow P$
as $\theta \to 0$, with $P$ carried by the highest-dimensional smooth
compact components of $N$, with intrinsic density proportional to

```text
f(u) (det(d^2 H / dt^2)(u))^(-1/2) dsigma(u)
```

with respect to the intrinsic surface measure $\sigma$ on those components.
**No escape coordinate, no total-variation conclusion, and no escaping-mass
law is stated or proved.** Compactness of the components is essential to the
proof (uniform normal quadratic bound); noncompact $N$ is not within the
checked scope.

## Comparison with R7

The R7 object (see `manuscript/r2_beta_phase/log_tail_section.tex`) is the
explicit two-dimensional Gaussian family

```text
Pi_{alpha,eps}(dx dy) proportional to
  exp[-exp(-x^2)(1+x^2)^{2 alpha} y^2 / (2 eps^2)] phi(x) phi(y) dx dy,
```

with attained noncompact minimum set $N_{R7} = \mathbb{R} \times \{0\}$,
normal coercivity $c(x) = e^{-x^{2}}(1+x^{2})^{2\alpha}$ that is positive at
every finite $x$ but tends to $0$ as $|x| \to \infty$, and a conclusion
in three tail-exponent regimes that includes an escape-dependent
coordinate change to a $t = e^{-x^{2}}(1+x^{2})^{\alpha} y / \varepsilon$
variable and a total-variation limit on the $(x, t)$ scale.

Hypothesis/conclusion line-by-line:

| Required R7 feature | Checked Hwang statement | Decision |
| --- | --- | --- |
| normalized-Laplace tilt form | Abstract + (1.1): $dP_\theta \propto e^{-H/\theta} dQ$ | supplied as common form, but supplies no escape law |
| attained minimum | (A2): $N = \{H = 0\}$ | supplied |
| noncompact minimum fibre ($N_{R7} = \mathbb{R} \times \{0\}$) | Theorem 2.1 / 3.1 require $N$ to be a finite union of connected components that are **smooth compact** manifolds | **not supplied** |
| normal coercivity allowed to decay to zero along the fibre at infinity | Theorem 3.1 proof uses compactness to extract a uniform positive normal quadratic bound on a tubular neighbourhood of $N$ | **not supplied**; the bound Hwang needs is false for R7 |
| non-tightness when minimum is noncompact (or escaping leading mass) | Proposition 2.1 covers the **no-minimum** case; Proposition 2.3 / Corollary 2.1 cover the compact-minimum weak-limit case; **no statement covers an attained-but-noncompact minimum with escaping mass** | **not supplied** |
| normalized probability escape law along the fibre | Hwang's conclusion is ordinary weak convergence supported on the **compact** highest-dimensional components of $N$; the displayed density is intrinsic on those components, not an escape-coordinate law | **not supplied** |
| total variation in an escape-dependent coordinate $(x, t)$ with $t = c(x) y / \varepsilon$ | not stated anywhere in the abstract, Propositions, or Theorems 2.1 / 3.1 | **not supplied** |

Hypothesis subsumption: R7 violates the compact-component clause of (A4)
and the normal-coercivity-uniformity clause used in the Theorem 3.1 proof,
at the level of the displayed Hwang text. Conclusion subsumption: Hwang's
weak-limit conclusion is on $N$ in the original coordinates; R7 needs
total variation in an **escape-dependent** coordinate transformation,
which Hwang does not state.

**Verdict: non-including at displayed scope.** The recovered Hwang text
does not instantiate R7. The non-inclusion is at the level of the printed
Hwang statements read; it does not rule out an unexamined cited result or
a generalization, and it does not by itself establish priority.

## Honest verdict

- Primary PDF: **recovered** (six-page publisher scan, SHA-256
  `b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf`,
  printed pages 1177--1182) in earlier on-disk captures; not re-fetched on
  2026-09-16 because Wayback connect timed out and external WebFetch was
  blocked.
- Primary theorem-page text (Theorems 2.1 and 3.1, Propositions 2.1--2.3,
  assumptions (A1)--(A5)): **recovered** from the rendered printed pages in
  the prior on-disk recovery; quoted/paraphrased verbatim above.
- Abstract: **re-recovered verbatim** via WebSearch on 2026-09-16.
- Source-limited items: none at the theorem-statement and hypothesis level;
  the verbatim Theorem 2.1 / 3.1 statements above are paraphrased from the
  earlier on-disk printed-page reading and are not directly pasted from a
  2026-09-16 fresh network fetch.
- Final R7 verdict line: **non-including at displayed scope.**
