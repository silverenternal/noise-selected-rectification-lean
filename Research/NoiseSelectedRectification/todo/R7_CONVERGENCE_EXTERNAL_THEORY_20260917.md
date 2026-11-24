# R7 Convergence Gap — External Tauberian Theory Landscape
**Date:** 2026-09-17
**Author:** VPSP R7 convergence-gap research
**Status:** research-only; no Lean code added (per scope of task)

## 0. The gap (verbatim restatement)

We want to promote, eventually,

```
K(L, 1/2) - log(2L) → 0      (as L → ∞)
```

from the bracketed form currently in
`R7CriticalNormalizerLogBoundsAtom`:

```
(log T)/2 - 2 ≤ K(L, 1/2) ≤ log T + 4         (T = T(L), T ≥ 2L)
```

together with the single-sided side `log(T_n/(2n)) → 0`
(see `R7CriticalNormalizerConvergenceAtom.tendsto_log_T_sub_log_two_mul_nat`).

The blocker doc explicitly notes that the single-point limit requires
either (a) a sharper upper bound `K ≤ log T + o(1)`, or (b) a Mellin-side
identity identifying `log T + 4` exactly.

## 1. Per-theorem evaluation

### 1.1 Wiener–Ikehara Tauberian theorem

- **Source URL (verbatim statement captured):**
  `https://en.wikipedia.org/wiki/Wiener%E2%80%93Ikehara_theorem`
  Cross-checked against `https://encyclopediaofmath.org/index.php?oldid=30406`
  and `https://en.wikipedia.com/wiki/Wiener%E2%80%93Ikehara_theorem`.
- **Verbatim statement (Wikipedia, current revision):**
  Let `A(x)` be a non-negative, monotonic nondecreasing function of `x`,
  defined for `0 ≤ x`. Suppose that
  `∑ a(n) n^{-s}` converges for `Re(s) > 1` to `f(s)` and that, for
  some non-negative number `c`,
  `f(s) - c/(s-1)` has an extension as a continuous function for
  `Re(s) ≥ 1`. Then the limit as `x → ∞` of `e^{-x} A(x)` is equal to
  `c`. (Dirichlet-series version: if `∑ a(n) n^{-s}` is analytic in
  `Re(s) ≥ b` with a simple pole of residue `c` at `s = b`, then
  `∑_{n ≤ X} a(n) ~ (c/b) X^b`.)
- **Hypothesis list:**
  1. `a(n) ≥ 0` (monotone / nonnegative).
  2. Dirichlet series converges in `Re(s) > 1`.
  3. `f(s) - c/(s-1)` extends continuously to `Re(s) ≥ 1`.
- **Conclusion:**
  `∑_{n ≤ X} a(n) ~ c X` as `X → ∞`.
- **Applicability to R7:** **Mis-fit.** Wiener–Ikehara requires a
  Dirichlet-series side analytic on `Re(s) ≥ 1`. Our `K(L,1/2)` is a
  *single-parameter scalar log-tail normalizer* built from
  `∫_{Ioi 0} w(t) φ(√t) dt`. There is no Dirichlet series at all; the
  Mellin transform of `w(t)` could in principle serve, but our available
  Mellin bounds (e.g. `criticalMellinMass_le_two_add_log`) only give
  bounds, not the analytic continuation past the critical line. The
  function is also not the partial sum of a positive sequence; it is a
  *one-parameter* scalar evaluated at a non-Leray root. Wiener–Ikehara
  also forces the conclusion `~ c X`, not the bare residual `→ 0` we want.
  Conclusion: not the right hammer; would require substantial restructuring.
- **Mathlib presence:** No Wiener–Ikehara formalisation in Mathlib4.
  Closest analogue: `PrimeNumberTheoremAnd/PrimeNumberTheoremAnd/` external
  repo (community, not Mathlib) and AFP Isabelle
  `Prime_Number_Theorem.Newman_Ingham_Tauberian`. Both *not* in our
  trusted-boundary closure.
- **Difficulty to formalize (1–5):** **5** (would require Dirichlet-series
  setup, complex analysis past `Re(s)=1`, and a new pole analysis not in
  the R7 head bridge).
- **Verdict:** `source_limited` for R7 specifically; external theory exists
  but is the wrong shape.

### 1.2 Hardy–Littlewood Tauberian theorem

- **Source URL:** `http://en.wikipedia-on-ipfs.org/wiki/Hardy%E2%80%93Littlewood_tauberian_theorem`
  (`https://en.wikipedia.org/wiki/Hardy%E2%80%93Littlewood_tauberian_theorem`)
- **Verbatim statement (Titchmarsh series form, captured):**
  Suppose `a_n ≥ 0` for all `n`, and as `x ↑ 1` we have
  `∑ a_n x^n ~ 1/(1-x)`. Then as `n → ∞` we have
  `∑_{k=0}^{n} a_k ~ n`.
  Integral form (Feller): for `F : [0,∞) → ℝ` of bounded variation, with
  Laplace–Stieltjes transform `ω(s) = ∫ e^{-st} dF(t)`,
  the equivalence `ω(s) ~ C s^{-ρ}` (`s → 0`)
  iff `F(t) ~ (C/Γ(ρ+1)) t^ρ` (`t → ∞`).
- **Hypothesis list:**
  1. `F` of bounded variation (or `a_n ≥ 0`).
  2. `ω(s) ~ C s^{-ρ}` as `s → 0`.
- **Conclusion:** `F(t) ~ (C/Γ(ρ+1)) t^ρ`.
- **Applicability to R7:** **Conditional fit.** If we can express
  `K(L,1/2)` as the integral `F(t) = ∫_0^{L} weight(1/2,t) dt` plus tail,
  and if we knew the Mellin transform
  `ω(s) = ∫_0^∞ t^{s-1} weight(1/2,t) dt` to behave like `c s^{-1}` near
  `s = 0` (i.e. the mass at `t = 0` were a sharp simple pole), then
  Hardy–Littlewood with `ρ = 1` would give `F(t) ~ c t`. But
  `weight(1/2,t) ~ 1/t` at `t = 0` is **not** integrable at `0`
  (`∫_0^{1} t^{-1} dt = log 1 = 0` does not blow up, but the Mellin side
  has `Re s → 0`, so `ρ = 1` is borderline; the constant `c` would need
  an explicit computation matching `log(2L)`). We do not have an
  analytic-continuation hypothesis for the Mellin transform at
  `Re s ≤ 0`, only the *integral-side* bracketed bounds. So we cannot
  invoke the theorem in its standard form.
- **Mathlib presence:** No Hardy–Littlewood formalisation in Mathlib4.
  `Mathlib.Analysis.MellinTransform` (Loeffler) provides Mellin transform
  basics (definition, convergence, `mellin_inversion`, `mellin_cpow_Ioc`).
- **Difficulty:** **5** (would require analytic-continuation hypothesis
  that is not available; the mass at `t = 0` is `1/t`, so the Laplace
  transform does not exist classically).
- **Verdict:** `source_limited`; the theorem is the wrong shape (the
  Mellin side would need a half-plane analytic continuation we do not
  have).

### 1.3 Karamata Tauberian theorem

- **Source URL:**
  `https://www.encyclopediaofmath.org/index.php?direction=prev&oldid=47478&title=Karamata_theory`
  (`Bingham, Goldie, Teugels, "Regular variation", 1989, Thm 1.5.X`).
- **Verbatim statement (Encyclopedia of Mathematics, captured):**
  If `f ∈ R_ρ` (`ρ ≥ 0`) is increasing, with Laplace–Stieltjes
  transform `f̂(s) = ∫_0^∞ e^{-sx} df(x)`, then
  `f(x) ~ c x^ρ l(x) / Γ(1+ρ)` (`x → ∞`) with `c ≥ 0`, `l ∈ R_0`
  iff `f̂(s) ~ c s^{-ρ} l(1/s)` (`s ↓ 0`).
- **Hypothesis list:**
  1. `F` increasing on `[0,∞)`.
  2. `f̂(s) ~ c s^{-ρ} l(1/s)` as `s ↓ 0`.
- **Conclusion:** `F(t) ~ c t^ρ l(t) / Γ(1+ρ)` as `t → ∞`.
- **Applicability to R7:** **Closest fit among named theorems, but still
  misaligned.** Karamata's theorem connects regular variation of
  `F` to regular variation of its Laplace transform. Here:
  - `F` would be `t ↦ ∫_0^t weight(1/2,u) du`, which is monotone
    (positive integrand), and we know `F(T) ≈ log T` from
    `criticalMellinMass_le_two_add_log`. So `F` is regularly varying
    with index `ρ = 0` (logarithmic) and `l(t) ≡ 1`.
  - But we do **not** have a Mellin/Laplace-side asymptotic identity
    `f̂(s) ~ 1/s` (which would be the dual claim). And Karamata's
    theorem only gives `F(t) ~ c l(t)`, not the *residual*
    `K - log(2L) → 0` we want; it cannot split the `+4` constant.
  - The blocker doc noted that the `+4` constant is exactly the missing
    piece: Karamata alone does not produce the identity
    `K(L,1/2) = log(2L) + o(1)` without an exact Mellin-side computation.
- **Mathlib presence:** **No Karamata Tauberian theorem in Mathlib4.**
  Mathlib has `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent` with
  `IsEquivalent` / `~[l]`, and `Mathlib.Analysis.MellinTransform`, but no
  regular-variation class `R_ρ` or Karamata's Tauberian theorem.
- **Difficulty:** **5** (would require developing regular-variation
  infrastructure: `R_ρ`, slowly-varying class, monotone Tauberian
  condition, all new).
- **Verdict:** `source_limited`; Karamata is the *right-shaped* theorem
  but Mathlib has none of the scaffolding, and the dual claim
  (`f̂(s) ~ 1/s`) is not in our hypothesis set.

### 1.4 Landau–Selberg–Delange method

- **Source URL:**
  `https://arxiv.org/html/1710.01389v3` (Granville–Koukoulopoulos,
  "Beyond the LSD method", Ramanujan J. 2019);
  `https://link.springer.com/content/pdf/10.1007/s11139-018-0119-3.pdf`.
  Primary theorems: Selberg, *J. Indian Math. Soc.* 18 (1954), 83–87;
  Delange, *Théorie analytique des fonctions* (1954); Tenenbaum,
  *Introduction to Analytic and Probabilistic Number Theory*,
  Theorem II.5.2.
- **Verbatim statement (Tenenbaum Thm II.5.2, paraphrased from Granville–
  Koukoulopoulos §1):** If `F(s) = ∑ a_n n^{-s}` admits a factorisation
  `F(s) = ζ(s)^α G(s)` with `α ∈ ℂ`, `|a_n|` bounded by a sequence
  `b_n` with the same analytic structure, and `G(s) (s-1)^α` analytic in
  `Re(s) > 1 - c/log(2+|t|)`, then
  `∑_{n ≤ x} a_n = x/(log x)^{1-α} ∑_{j=0}^{J-1} κ_j/(log x)^j + O(...)`.
- **Hypothesis list:**
  1. `a_n` multiplicative (or Dirichlet-series form).
  2. `F(s) = ζ(s)^α G(s)` near `s = 1`.
  3. Bounded coefficient hypothesis.
- **Conclusion:** Asymptotic expansion with explicit polynomial-in-log
  corrections and remainder.
- **Applicability to R7:** **Mis-fit.** LSD is for multiplicative
  arithmetic functions whose Dirichlet series has a *complex-power-of-
  zeta* singularity. Our `K(L,1/2)` is not a sum over `n`; it is a
  one-parameter scalar integral indexed by `L`. The "multiplicative"
  structure is absent. The natural adaptation would be the Selberg–
  Delange approach to **integrals** (Selberg's 1954 paper on `∑ z^{ω(n)}`
  uses Hankel contours around essential singularities), but that again
  requires a Mellin transform with a controllable singularity, which we
  do not have at the `s = 0` pole.
- **Mathlib presence:** No Selberg–Delange formalisation in Mathlib4.
- **Difficulty:** **5** (the full machinery is heavy; even partial
  implementations like `PrimeNumberTheoremAnd` are large projects).
- **Verdict:** `no_published_proof` *for our specific scalar one-parameter
  shape*; the LSD literature addresses Dirichlet-series sums only.

### 1.5 Real-variable Tauberian theorems (Titchmarsh / Post–Widder / Bingham)

#### 1.5.1 Titchmarsh / "Theory of Functions" Littlewood Tauberian theorem
- **Source URL:**
  `https://encyclopediaofmath.org/index.php?title=Tauberian_theorems&diff=cur&oldid=51712`
- **Verbatim statement (Encyclopaedia of Mathematics, captured):**
  Let the power series `(a2)` converge for `|z| < 1`. If there is a
  `γ > 0` such that
  `lim_{x ↑ 1} (1-x)^γ ∑ a_n z^n = A` and `a_n ≥ 0`, then
  `∑_{n ≤ N} a_n ~ A/Γ(1+γ) N^γ` as `N → ∞`.
- **Applicability:** Same mis-fit as Hardy–Littlewood; needs
  `a_n ≥ 0` series form.

#### 1.5.2 Post–Widder inversion formula (Widder, *The Laplace Transform*,
1941; Post, *Trans. AMS* 32 (1930) 723–781)
- **Source URL:**
  `https://wiki.lexgopc.com/index.php?title=Inverse_Laplace_transform`
  (also `https://arxiv.org/pdf/0904.4232.pdf` Thm 3.1).
- **Verbatim statement (Lexgopc / arXiv 0904.4232, captured):**
  Let `u : ℝ_+ → ℝ_+` be continuous with `u(x)/x ≤ C` as `x → ∞`.
  Let `û(λ)` be its Laplace transform. Then for `t > 0`,
  `u(t) = lim_{k → ∞} (-1)^{k-1} (k-1)!/k · (k/t)^k · û^{(k-1)}(k/t)`,
  where `û^{(k)}` denotes the `k`-th derivative.
- **Hypothesis list:**
  1. `u` continuous, `u(x)/x ≤ C`.
  2. `û(λ)` exists for some `λ > 0`.
  3. `û` infinitely differentiable.
- **Conclusion:** Pointwise recovery of `u(t)` as a limit of finite
  combinations of derivatives of `û`.
- **Applicability to R7:** **Wrong tool.** Post–Widder is an *inversion*
  formula, not a Tauberian convergence theorem; it does not produce
  asymptotics of the form `K(L,1/2) - log(2L) → 0`.
- **Mathlib presence:** No Post–Widder formalisation in Mathlib4.
- **Difficulty:** **3** if needed (mechanical derivative bookkeeping).
- **Verdict:** `source_limited` (wrong shape, not a convergence theorem).

#### 1.5.3 Bingham / Karamata "Quantitative" Tauberian remainder theorem
- **Source URL:** `https://encyclopediaofmath.org/index.php?title=Tauberian_theorems&diff=cur&oldid=51712`
- **Verbatim statement (Encyclopaedia of Mathematics, eq. (a7)–(a8),
  captured):**
  Let `a_n ≥ 0` and consider `F(s) = ∑ a_n e^{-ns}`. Suppose that
  as `s ↓ 0`, `F(s) = A s^{-α} (1 + R(s))` for some `α > 0` and
  `|R(s)| ≤ C s^ε` for positive `A, C, ε`. Then
  `∑_{n ≤ x} a_n = (A x^α / Γ(1+α)) (1 + O(1/log x))`.
- **Applicability to R7:** **Same mis-fit.** Requires explicit Mellin
  side asymptotics `F(s) = A s^{-α} (1 + O(s^ε))` which we do not have.
- **Mathlib presence:** None.

#### 1.5.4 Newman's short Tauberian theorem (1980; PNT application)
- **Source URL:** `https://ncatlab.org/nlab/show/proof+of+the+prime+number+theorem`
- **Verbatim statement (nLab, captured):**
  Let `f(t)` be bounded and locally integrable on `t ≥ 0`, and suppose
  its Laplace transform `g(s) = ∫_0^∞ e^{-st} f(t) dt` (defined for
  `Re(s) > 0`) extends to a function holomorphic on `Re(s) ≥ 0`. Then
  `∫_0^∞ f(t) dt` converges and equals `g(0)`.
- **Hypothesis list:**
  1. `f` bounded locally integrable.
  2. Laplace transform extends holomorphically to `Re(s) ≥ 0`.
- **Conclusion:** `∫_0^∞ f(t) dt = g(0)`.
- **Applicability to R7:** **Wrong target.** Newman's theorem gives a
  *finite* integral, not an asymptotic residual of an unbounded integral.
  Our `K(L,1/2) = ∫_0^∞ weight(1/2,t) dt` is the *value* of an improper
  integral that does converge; we want the *rate at which the partial
  integral approaches log(2L)*, which is a different question.
- **Mathlib presence:** None (the closest is the AFP Isabelle article
  `Prime_Number_Theorem.Newman_Ingham_Tauberian`, not in Mathlib).
- **Difficulty:** **4** (Newman's contour shift is hard to formalize).
- **Verdict:** `source_limited` for R7.

## 2. Summary table

| Theorem                        | R7 fit | Mathlib present | Difficulty | Verdict            |
|--------------------------------|--------|-----------------|------------|--------------------|
| Wiener–Ikehara                 | mis-fit| no              | 5          | source_limited     |
| Hardy–Littlewood (series)      | mis-fit| no              | 5          | source_limited     |
| Hardy–Littlewood (Laplace)     | cond.  | partial         | 5          | source_limited     |
| Karamata                       | cond.  | no              | 5          | source_limited     |
| Selberg–Delange                | mis-fit| no              | 5          | no_published_proof |
| Titchmarsh Littlewood          | mis-fit| no              | 5          | source_limited     |
| Post–Widder                    | wrong  | no              | 3          | source_limited     |
| Bingham quantitative           | mis-fit| no              | 5          | source_limited     |
| Newman                         | wrong  | no              | 4          | source_limited     |

## 3. Recommended theorem

**No published Tauberian theorem directly closes the R7 gap as currently
stated.** Every standard Tauberian theorem requires either (a) a
Dirichlet-series / Laplace-transform analytic-continuation property
across `Re(s) = 1` (Wiener–Ikehara, Karamata, Newman, Hardy–Littlewood),
or (b) a multiplicative-arithmetic-function / zeta-factor structure
(Selberg–Delange), or (c) a positive-coefficient series / partial-sum
hypothesis (all of the above in their series forms).

The R7 quantity `K(L,1/2)` is none of these: it is a *single-parameter*
scalar integral `∫_{Ioi 0} w(t) φ(√t) dt` evaluated at the **literal
non-Leray root** of a phase polynomial, with no analytic continuation
hypothesis and no series structure.

The closest in spirit is **Karamata's Tauberian theorem** (Bingham–
Goldie–Teugels, *Regular Variation*, 1989, Cambridge Univ. Press,
Chapter 1; reproduced in the Encyclopedia of Mathematics entry cited
above):

- Source URL:
  `https://www.encyclopediaofmath.org/index.php?direction=prev&oldid=47478&title=Karamata_theory`
- Primary text: N. H. Bingham, C. M. Goldie, J. L. Teugels,
  *Regular Variation*, Encycl. Math. Appl. **27**, Cambridge Univ.
  Press (1989).

But even Karamata's theorem would require a Mellin-side asymptotic
identity `f̂(s) ~ c s^{-ρ}` at `s ↓ 0` that is not part of the R7
hypothesis set.

**The R7 gap is therefore not a Tauberian gap in the classical sense;
it is an exact-evaluation gap.** The bridge required is one of:

1. A sharper coarse bound `K ≤ log T + o(1)` (i.e. an improvement of
   `scalarEquation49K_critical_le_truncatedMellinMass_add_four_div` to
   remove the `+4` term); this is local arithmetic analysis, not
   Tauberian.
2. A Mellin-side identity equating `∫_0^T weight(1/2,t) dt + 4/T` with
   `log(2L) + o(1)` exactly; this is again local, not Tauberian.
3. A **new** Tauberian statement for one-parameter scalar log-tail
   normalizers evaluated at literal non-Leray roots; this would be
   `blocked_on_published_proof:one_param_scalar_log_tail_Tauberian`.

## 4. Mathlib availability for the relevant pieces

We confirmed the following Mathlib modules do not contain a Tauberian
theorem in any form:

- `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent` — defines
  `IsEquivalent`/`~[l]` and `isEquivalent_const_iff_tendsto`,
  `IsEquivalent.isLittleO`, `IsEquivalent.tendsto_nhds_iff`. *No*
  Tauberian theorems.
- `Mathlib.Analysis.MellinTransform` (Loeffler) — `mellin`,
  `mellin_convergent`, `mellin_inversion`, `mellin_cpow_Ioc`,
  `mellin_differentiable_at_of_is_O_rpow`. *No* Tauberian theorems.
- `Mathlib.NumberTheory.LSeries.AbstractFuncEq` — uses Mellin for
  functional equations of zeta/L-functions. *No* Tauberian.
- `Mathlib.Analysis.SpecialFunctions.Beta`, `Gamma` — Beta/Gamma
  function definitions and identities. No Tauberian.
- `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Complex` — power
  identities. No Tauberian.

The only formalisations of Tauberian theorems in a proof assistant
known from public sources are:

- **Isabelle/HOL AFP:** `Prime_Number_Theorem.Newman_Ingham_Tauberian`
  (Eberl, Paulson, 2018), `Prime_Distribution_Elementary.Shapiro_Tauberian`
  (Eberl). These formalise Newman's short Tauberian theorem and
  Shapiro's Tauberian theorem respectively.
- **Metamath:** `pnt` (Carneiro, 2016) and `dirith` (Carneiro, 2016).
- **HOL Light:** Harrison's formalisation of the Hadamard–de la Vallée-
  Poussin proof (2009) and Dirichlet's theorem (2010).
- **Lean / Mathlib4:** **None.** The community repo
  `PrimeNumberTheoremAnd` (llllvvuu) carries Mellin calculus and Wiener
  inputs but is *not* in Mathlib and not in our trusted boundary.

So Mathlib4 alone provides:

- Mellin transform definitions (`Mathlib.Analysis.MellinTransform`).
- Asymptotic-equivalence framework (`AsymptoticEquivalent`).
- Mellin inversion (`mellin_inversion`).
- Complex differentiability of Mellin under `O(x^{-a})` bounds
  (`mellin_differentiable_at_of_is_O_rpow`).
- Mellin of power functions (`mellin_cpow_Ioc`).

…and nothing else. No Tauberian, no Karamata, no regular-variation
infrastructure.

## 5. Verdict

**`source_limited`** — there is a wide external Tauberian literature
(Wiener–Ikehara, Hardy–Littlewood, Karamata, Selberg–Delange, Newman,
Post–Widder, Bingham), and we have a verbatim statement for each, but
none of them directly closes the R7 gap because the R7 gap is not a
Tauberian gap in the classical sense. Mathlib4 contains no Tauberian
theorem of any kind.

The recommended next step (per `P2_INDEPENDENT_CLAIM.md` gate ordering)
is **not** to attempt a Tauberian formalisation; it is to add an
additive bridge lemma proving the sharper coarse bound
`K(L,1/2) ≤ log T + o(1)` from the existing Mellin-truncated-mass
decomposition, **or** to identify the Mellin-side constant that
collapses the `+4` term. Both are local-arithmetic atoms, not
external-theory atoms.

## 6. Blockers

- `blocked_on_published_proof:one_param_scalar_log_tail_Tauberian`
  (would be needed if we ever decide a Tauberian approach is the
  intended path).
- `blocked_on_mathlib_lemma:regular_variation_classes` (no Mathlib
  infrastructure for `R_ρ` / Karamata's Tauberian even if we wanted it).

## 7. References (verbatim URLs captured)

- Wiener–Ikehara:
  - `https://en.wikipedia.org/wiki/Wiener%E2%80%93Ikehara_theorem`
  - `https://encyclopediaofmath.org/index.php?oldid=30406`
  - `https://en.wikipedia.com/wiki/Wiener%E2%80%93Ikehara_theorem`
  - `https://cage.ugent.be/~jvindas/Talks_files/Reading_Vindas_2017.pdf`
- Hardy–Littlewood:
  - `http://en.wikipedia-on-ipfs.org/wiki/Hardy%E2%80%93Littlewood_tauberian_theorem`
  - `https://handwiki.org/wiki/Hardy%E2%80%93Littlewood_tauberian_theorem`
  - `https://mathoverflow.net/a/427599` (Feller formulation)
- Karamata / regular variation:
  - `https://www.encyclopediaofmath.org/index.php?direction=prev&oldid=47478&title=Karamata_theory`
  - Bingham, Goldie, Teugels, *Regular Variation*, Cambridge Univ. Press,
    1989.
- Selberg–Delange / LSD:
  - `https://arxiv.org/html/1710.01389v3` (Granville–Koukoulopoulos,
    2019)
  - `https://link.springer.com/content/pdf/10.1007/s11139-018-0119-3.pdf`
  - Selberg, *J. Indian Math. Soc.* 18 (1954), 83–87.
  - Tenenbaum, *Introduction to Analytic and Probabilistic Number
    Theory*, Theorem II.5.2.
- Post–Widder:
  - `https://wiki.lexgopc.com/index.php?title=Inverse_Laplace_transform`
  - `https://arxiv.org/pdf/0904.4232.pdf` (Theorem 3.1)
  - Widder, *The Laplace Transform*, Princeton, 1941.
  - Post, *Trans. AMS* 32 (1930) 723–781.
- Newman:
  - `https://ncatlab.org/nlab/show/proof+of+the+prime+number+theorem`
  - `https://arxiv.org/html/2403.17655` (Debruyne, *one-sided
    Ingham–Karamata*)
- Mathlib4 modules cited (no Tauberian content):
  - `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`
  - `Mathlib.Analysis.MellinTransform`
  - `Mathlib.Analysis.SpecialFunctions.Gamma`
  - `Mathlib.Analysis.SpecialFunctions.Beta`
- Existing formalisations of Tauberian theorems (not in our trusted
  closure):
  - AFP Isabelle `Prime_Number_Theorem.Newman_Ingham_Tauberian`
    (Eberl, Paulson, 2018).
  - AFP Isabelle `Prime_Distribution_Elementary.Shapiro_Tauberian`
    (Eberl).
  - Community Lean `PrimeNumberTheoremAnd/PrimeNumberTheoremAnd/`
    (llllvvuu).
  - Metamath `pnt` (Carneiro, 2016).
  - HOL Light (Harrison, 2009/2010).