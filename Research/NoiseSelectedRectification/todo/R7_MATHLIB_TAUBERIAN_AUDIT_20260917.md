# R7 Mathlib Tauberian / Laplace-method Infrastructure Audit (2026-09-17)

## Scope

Audit the locally-available Mathlib (pinned Lean `v4.32.1`, Mathlib from
`/home/hugo/codes/noise-selected-rectification-lean/.lake/packages/mathlib`)
for Tauberian / Laplace-method / Mellin-inversion / Gaussian-tail infrastructure
needed by the Phase-II / R7 asymptotic program. Catalogue the names that are
already available, identify the gaps, and estimate formalisation effort for the
missing pieces.

This is a *rolling-stock audit* only; it adds no Lean declarations. Per the
trusted-boundary policy, every theorem promoted out of this audit must be added
to `scripts/NSRTrustedBoundary.lean` and verified by
`bash scripts/check_nsr_trusted_boundary.sh` before use in a main theorem.

## Method

Searches performed (absolute paths; Mathlib root = `/home/hugo/codes/noise-selected-rectification-lean/.lake/packages/mathlib/Mathlib`):

- `grep -rln "Tauberian\|tauberian" --include="*.lean" <Mathlib root>` → 0 hits.
- `grep -rln "laplace_method\|LaplaceMethod\|laplaceTransform\|LaplaceTransform" --include="*.lean" <Mathlib root>` → 0 hits.
- `grep -rln "Wiener.*Tauberian\|Hardy.*Littlewood.*Tauberian\|Karamata\|Selberg.*Delange\|PostWidder\|WienerIkehara" --include="*.lean" <Mathlib root>` → only `NumberTheory/LSeries/PrimesInAP.lean` matches (`LFunctionResidueClassAux` doc-comment mentions Wiener–Ikehara but the theorem itself is not formalised).
- `grep -rln "MellinTransform\|mellinTransform" --include="*.lean" <Mathlib root>` → 3 hits: `Analysis/MellinTransform.lean`, `Analysis/MellinInversion.lean`, `Analysis/SpecialFunctions/Gamma/Deriv.lean`, `NumberTheory/LSeries/AbstractFuncEq.lean`.
- `grep -rln "exp_neg_mul_sq\|integral_gaussian" --include="*.lean" <Mathlib root>` → `Analysis/SpecialFunctions/Gaussian/{GaussianIntegral, PoissonSummation, FourierTransform}.lean`.
- `grep -rln "exp_neg_integrableOn_Ioi\|integrableOn_exp" --include="*.lean" <Mathlib root>` → `MeasureTheory/Integral/ExpDecay.lean`, `Analysis/SpecialFunctions/ImproperIntegrals.lean`.
- `grep -rln "saddle_point\|steepest_descent\|method_of_steepest_descent" --include="*.lean" <Mathlib root>` → `Order/SaddlePoint.lean` (game theory) only; no analytic saddle-point lemma.

The summary that follows is partitioned into **what is in Mathlib**, **what is
absent** (the gaps), and the **bridging effort** each gap would cost.

## 1. Mathlib inventory — relevant available infrastructure

### 1.1 Mellin transform (Lawrence Wu, 2024)

File: `Mathlib/Analysis/MellinTransform.lean`, `Mathlib/Analysis/MellinInversion.lean`.

- `MellinConvergent` (def, line 45 of `MellinTransform.lean`).
- `MellinConvergent.const_smul`, `cpow_smul`, `comp_mul_left`, `comp_rpow` (lines 48–84).
- `Complex.VerticalIntegrable` (def, line 86).
- `mellin`, `mellinInv` (defs, lines 91 and 96).
- `mellin_cpow_smul`, `mellin_const_smul`, `mellin_div_const`, `mellin_comp_rpow`,
  `mellin_comp_mul_left`, `mellin_comp_mul_right`, `mellin_comp_inv` (lines 100–154).
- `HasMellin`, `hasMellin_add`, `hasMellin_sub`, `hasMellin_const_smul` (lines 160–175).
- `mellin_convergent_iff_norm`, `mellin_convergent_top_of_isBigO`,
  `mellin_convergent_zero_of_isBigO`, `mellin_convergent_of_isBigO_scalar`,
  `mellinConvergent_of_isBigO_rpow`, `mellin_hasDerivAt_of_isBigO_rpow`,
  `mellin_differentiableAt_of_isBigO_rpow`, `mellinConvergent_of_isBigO_rpow_exp`,
  `mellin_differentiableAt_of_isBigO_rpow_exp` (lines 188–428).
- `hasMellin_one_Ioc`, `hasMellin_cpow_Ioc` (lines 438 and 453).
- **Mellin inversion** in `Analysis/MellinInversion.lean`:
  - `mellin_eq_fourier` (line 49): reduces `mellin f s` to a Fourier integral
    on the log-axis.
  - `mellinInv_eq_fourierInv` (line 75): inverse Mellin via Fourier inverse.
  - `mellinInv_mellin_eq` (line 98): the inversion identity
    `mellinInv σ (mellin f) x = f x` under integrability + vertical
    integrability + continuity.

Excerpt (Mellin inversion file, lines 91–106):
```lean
theorem mellinInv_mellin_eq (σ : ℝ) (f : ℝ → E) {x : ℝ} (hx : 0 < x)
    (hf : MellinConvergent f σ) (hFf : VerticalIntegrable (mellin f) σ)
    (hfx : ContinuousAt f x) :
    mellinInv σ (mellin f) x = f x
```

This is the only full *inversion* statement Mathlib has. There is **no**
Wiener–Ikehara, **no** Hardy–Littlewood, **no** Karamata, **no** Post–Widder,
**no** Selberg–Delange.

### 1.2 Gaussian integrability and tail behaviour

File: `Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean`.

- `exp_neg_mul_sq_isLittleO_exp_neg` (line 47): `exp(-b x²) = o(exp(-x))` for `0 < b`.
- `rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg` (line 58): `|x|^s exp(-b x²) = o(exp(-x))`.
- `integrableOn_rpow_mul_exp_neg_mul_sq` (line 109): `|x|^s exp(-b x²)` integrable on `ℝ` for `s > -1`, `b > 0`.
- `integrable_rpow_mul_exp_neg_mul_sq` (line 114).
- `integrable_exp_neg_mul_sq` (line 133): `exp(-b x²)` integrable on `ℝ` for `b > 0`.
- `integrableOn_Ioi_exp_neg_mul_sq_iff` (line 137): iff-form on `Ioi 0`.
- `integrable_exp_neg_mul_sq_iff` (line 148).
- `integrable_mul_exp_neg_mul_sq` (line 152): `x · exp(-b x²)` integrable.
- `norm_cexp_neg_mul_sq`, `integrable_cexp_neg_mul_sq`,
  `integrable_mul_cexp_neg_mul_sq`, `integral_mul_cexp_neg_mul_sq` (lines 156–176, complex versions).
- `integral_gaussian_sq_complex` (line 197), `integral_gaussian` (line 228),
  `integral_gaussian_complex` (line 254), `integral_gaussian_complex_Ioi` (line 293),
  `integral_gaussian_Ioi` (line 307): explicit closed-form values.
- `Real.Gamma_one_half_eq`, `Complex.Gamma_one_half_eq` (lines 324, 339).
- `Real.Gamma_nat_add_one_add_half`, `Real.Gamma_nat_add_half` (lines 347, 359).

### 1.3 Pure-exponential integrability

File: `Mathlib/MeasureTheory/Integral/ExpDecay.lean` (David Loeffler, 2022).

- `exp_neg_integrableOn_Ioi` (line 31):
  ```lean
  theorem exp_neg_integrableOn_Ioi (a : ℝ) {b : ℝ} (h : 0 < b) :
      IntegrableOn (fun x : ℝ => exp (-b * x)) (Ioi a)
  ```
- `integrable_of_isBigO_exp_neg` (line 41): `f =O[atTop] exp(-b x)` for `b > 0` plus continuity on `[a, ∞)` ⇒ `IntegrableOn f (Ioi a)`.

### 1.4 `x^k · exp(-c x)` bounds and sums

File: `Mathlib/Analysis/SumIntegralExpDecay.lean` (Sébastien Gouëzel, Pietro Monticone, 2025).

- `intervalIntegral_pow_mul_exp_neg_le` (line 23): `∫_0^M x^k e^{-cx} dx ≤ k! / c^{k+1}`.
- `sum_Ico_pow_mul_exp_neg_le` (line 42), `sum_Iic_pow_mul_exp_neg_le` (line 65), `sum_Iic_pow_mul_two_pow_neg_le` (line 69): discrete analogues with the `e^c k! / c^{k+1}` and `2^c k! / (log 2 c)^{k+1}` prefactors.

These already cover the "Laplace-method-style" *integrated* / *summed* bound
that one would need to write down `∫ exp(-b x² + 2 μ x) dx` in closed form
via `Gamma(1/2)`. They do *not* cover the asymptotics of the *outer* integral
that the saddle-point / Laplace method requires.

### 1.5 Complex-line Gaussian / Fourier multipliers

File: `Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean`.

- `integrable_cexp_neg_mul_sq_add_real_mul_I` (line 122).
- `integrable_cexp_neg_mul_sq_norm_add` (line 273).
- `integrable_cexp_neg_mul_sum_add` (line 251).
- `norm_cexp_neg_mul_sq_add_mul_I` (line 54).
- `integral_cexp_neg_mul_sq_add_real_mul_I` (line 133).
- `integral_cexp_neg_mul_sq_norm_add` (line 321).

### 1.6 Poisson summation and lattice Gaussian sums

File: `Mathlib/Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean`.

- `tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact` (line 69).
- `isLittleO_exp_neg_mul_sq_cocompact` (line 79).
- `Real.tsum_exp_neg_mul_int_sq` (line 123), `Complex.tsum_exp_neg_mul_int_sq` (line 118) — θ-function heat-kernel evaluations.

### 1.7 Improper-integral infrastructure

File: `Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean`.

- `integrableOn_exp_Iic`, `integrableOn_exp_neg_Ioi`, `integral_exp_Iic`,
  `integral_exp_neg_Ioi`, `integral_exp_Iic_zero`, `integral_exp_neg_Ioi_zero` (lines 37–61).
- `integrableOn_exp_mul_complex_Ioi`, `integrableOn_exp_mul_complex_Iic`,
  `integrableOn_exp_mul_Ioi`, `integrableOn_exp_mul_Iic` (lines 64–83) — same for `exp(a·x)`.
- `integral_exp_mul_complex_Ioi`, `integral_exp_mul_complex_Iic`,
  `integral_exp_mul_Ioi`, `integral_exp_mul_Iic` (lines 88–110) — closed forms.
- `integrableOn_add_rpow_Ioi_of_lt`, `integrableOn_Ioi_rpow_of_lt`,
  `integrableOn_Ioi_rpow_iff`, `integrableAtFilter_rpow_atTop_iff`,
  `not_integrableOn_Ioi_rpow`, `setIntegral_Ioi_zero_rpow`,
  `integral_Ioi_rpow_of_lt` (lines 116–177).
- `integrableOn_Ioi_norm_cpow_of_lt`, `integrableOn_Ioi_cpow_of_lt`,
  `integrableOn_Ioi_norm_cpow_iff`, `integrableOn_Ioi_cpow_iff`,
  `integrableOn_Ioi_deriv_ofReal_cpow`, `integrableOn_Ioi_deriv_norm_ofReal_cpow`,
  `not_integrableOn_Ioi_cpow`, `setIntegral_Ioi_zero_cpow`,
  `integral_Ioi_cpow_of_lt` (lines 185–246) — same for `cpow`.
- `integrable_inv_one_add_sq`, `integral_Iic_inv_one_add_sq`,
  `integral_Ioi_inv_one_add_sq`, `integral_univ_inv_one_add_sq` (lines 269–287).

### 1.8 Asymptotics

`Mathlib/Analysis/Asymptotics/{Defs, Lemmas, Theta, ExpGrowth, LinearGrowth,
SuperpolynomialDecay, SpecificAsymptotics, Completion, TVS,
AsymptoticEquivalent}.lean` all exist and provide `IsBigO`, `IsLittleO`,
`IsEquivalent`, `IsTheta`, `Tendsto`, growth/decay lemmas
(`exp_neg_mul_rpow_isLittleO_exp_neg` at line 34 of `ImproperIntegrals.lean`,
`isLittleO_exp_neg_mul_sq_cocompact` at line 79 of `PoissonSummation.lean`,
`exp_neg_mul_sq_isLittleO_exp_neg` at line 47 of `GaussianIntegral.lean`, …).

### 1.9 Gamma function and Gamma integrals

- `Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean` — `Real.Gamma`, `Complex.Gamma`, `Gamma_eq_integral`.
- `Mathlib/MeasureTheory/Integral/Gamma.lean` — change-of-variables Gamma integral lemmas.
- `Mathlib/Analysis/SpecialFunctions/Gamma/BohrMollerup.lean` — Bohr–Mollerup theorem (Gamma is the unique log-convex interpolation of `n!`).
- `Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean`, `Gamma/Deligne.lean`,
  `Gamma/Deriv.lean` — differentiability, Bohr–Mollerup, Beta function.

### 1.10 Circle / contour integrals (used by complex Tauberian arguments)

- `Mathlib/Analysis/Complex/Poisson.lean` — Poisson kernel, circle averages.
- `Mathlib/Analysis/Complex/Harmonic/Poisson.lean` — harmonic Poisson integral.
- `Mathlib/Analysis/Complex/ValueDistribution/FirstMainTheorem.lean`,
  `Cartan.lean`, `Proximity/*` — Nevanlinna / value-distribution theory (a
  downstream user of Tauberian arguments, not a Tauberian theorem itself).

### 1.11 Fourier / Riemann–Lebesgue

`Mathlib/Analysis/Fourier/{FourierTransform, FourierTransformDeriv, Inversion,
LpSpace, PoissonSummation, RiemannLebesgueLemma, Convolution, ZMod}.lean` and
`Distribution/{FourierMultiplier, SchwartzSpace/Fourier, TemperedDistribution}.lean`.
The Riemann–Lebesgue lemma `Real.zero_at_infty_fourier` (line 215 of
`RiemannLebesgueLemma.lean`) and the half-period translation lemma
`fourierIntegral_half_period_translate` (line 64) are the Tauberian-side
toolkit Mathlib exposes in this area; nothing stronger is shipped.

## 2. Absent / gap inventory

Notation: gaps marked `blocked_on_mathlib_lemma:<name>` are *expected to be
formalisable from scratch* inside the research tree, not "missing from
Mathlib and unreachable". The `blocked_on_published_proof` tag is reserved
for theorems that need an external primary text we cannot reach.

### 2.1 Wiener–Ikehara Tauberian theorem

`blocked_on_mathlib_lemma:wiener_ikehara` (general L-function form).

The PrimesInAP file stops at the construction of `LFunctionResidueClassAux` and
its continuity off zeros; the *Tauberian step* (jump from analytic continuation
plus boundary non-vanishing to asymptotic coefficient formula) is not in
Mathlib. Closest stepping stones already shipped: `MellinConvergent`,
`VerticalIntegrable`, `mellin_eq_fourier`, `hasMellin_one_Ioc`. Effort: medium
(150–300 lines once a contour-shift / rectangle lemma is added).

### 2.2 Hardy–Littlewood Tauberian theorem

`blocked_on_mathlib_lemma:hardy_littlewood_tauberian` (general form).

Mathlib has `ZeroAtInftyFourier` and `tendsto_integral_exp_smul_cocompact`
(line 180 of `RiemannLebesgueLemma.lean`) which together cover the "easy"
direction (Riemann–Lebesgue). No one-sided / Abel / monotone density Tauberian
direction. Effort: large (500+ lines, needs a one-sided Fourier multiplier
lemma and a monotonicity lemma in measure).

### 2.3 Karamata Tauberian theorem (regular variation)

`blocked_on_mathlib_lemma:karamata_tauberian`.

Mathlib has zero regular-variation infrastructure (`grep` for
`regularly.varying` returns nothing). Stepping stone: `IsBigO_rpow_*`,
`isTheta_exp_neg_mul_sq_cocopact`, `exp_atTop`, `exp_atBot` plus a definition
of `SlowlyVarying` / `RegularlyVarying` that needs to be written from scratch.
Effort: large (700+ lines including the slowly-varying definition, Karamata
density theorem, Karamata Tauberian).

### 2.4 Selberg–Delange method

`blocked_on_mathlib_lemma:selberg_delange`.

Closest existing infrastructure: `mellin_eq_fourier`,
`mellin_differentiableAt_of_isBigO_rpow`, `hasMellin_one_Ioc`. There is no
Wiener–Ikehara upstream, no asymptotic Mellin-inversion lemma. Effort: very
large (1000+ lines, depends on the Wiener–Ikehara gap above).

### 2.5 Post–Widder real-variable Tauberian

`blocked_on_mathlib_lemma:post_widder`.

Closest stepping stones: `mellin_eq_fourier`, `mellinInv_mellin_eq`,
`integrableOn_Ioi_exp_neg_mul_sq`, `integrable_exp_neg_mul_sq`. Effort:
medium-large (300–500 lines, depends on a one-sided Fourier multiplier
regularity lemma which Mathlib also lacks).

### 2.6 Saddle-point / steepest-descent step

`blocked_on_mathlib_lemma:lagrange_chauchy_amplitude` (the standard
Laplace-method outer integral).

`Order/SaddlePoint.lean` is game-theoretic; no analytic saddle-point lemma.
Closest stepping stones: `integrable_exp_neg_mul_sq`,
`norm_cexp_neg_mul_sq_add_mul_I`, `isLittleO_exp_neg_mul_sq_cocopact`, plus a
change-of-variables lemma near a non-degenerate critical point that needs to
be built from `ContDiff` + `LocalHomeomorph` infrastructure. Effort: very large
(1500+ lines; this is essentially the formalisation of Wong §II or
Bleistein–Handelsman §6).

### 2.7 `integrableOn_Ioi_exp_neg_half_div` (the specific item called out in the brief)

Already covered by `integrable_exp_neg_mul_sq` (set `b = 1/2`) and
`integrableOn_Ioi_exp_neg_mul_sq_iff`. No gap.

### 2.8 `integrableOn_Ioi (fun x => x^k * exp (-c x))` for general `k ∈ ℕ`

Covered by `integrableOn_rpow_mul_exp_neg_rpow` (line 63 of
`ImproperIntegrals.lean`) for `s > -1`. The discrete-sum counterpart is in
`Analysis/SumIntegralExpDecay.lean`.

## 3. Bridging effort estimate (top-down)

| Gap | Closest Mathlib lemma | Estimated new code |
|---|---|---|
| Wiener–Ikehara (L-function) | `mellin_eq_fourier`, `VerticalIntegrable` | 150–300 lines (depends on a contour-shift lemma, itself ~150 lines using `CircleIntegrable` + `ResidueTheorem`). |
| Hardy–Littlewood Tauberian | `Real.zero_at_infty_fourier`, `integrable_of_isBigO_exp_neg` | 500+ lines (one-sided Fourier multiplier + monotone-density lemma). |
| Karamata Tauberian | (none) | 700+ lines (definition + density theorem + Tauberian). |
| Selberg–Delange | Wiener–Ikehara (above) | 1000+ lines, blocker on §3.1. |
| Post–Widder real-variable | `mellinInv_mellin_eq`, `integrable_exp_neg_mul_sq` | 300–500 lines. |
| Saddle-point / Laplace | `integrable_exp_neg_mul_sq`, `norm_cexp_neg_mul_sq_add_mul_I` | 1500+ lines (essentially re-doing Wong §II). |

## 4. Hard blockers

None of the gaps above are *primary-source* blockers: every entry can in
principle be formalised from standards textbooks (Wong 1989, Bleistein–
Handelsman 1986, Titchmarsh chap. III, Post–Widder 1940, Bingham–Goldie–
Teugels 1987, Selberg 1954, Delange 1954). Per Rule 7, none of these primary
texts is paraphrased into the project until the corresponding Mathlib gap is
either closed or declared `blocked_on_published_proof`.

`source_limited`: no quote from any of the cited primary sources has been
entered into the audit; the table in §3 is an internal engineering estimate
and not a translation.

## 5. Audit findings (TL;DR for the charter)

1. Mathlib (Lean 4.32.1, Mathlib from this lake) has full Mellin-transform
   infrastructure (definitions, vertical integrability, inversion via Fourier)
   and a solid `exp(-b x²)` integrability / integral layer
   (`GaussianIntegral.lean`, `ExpDecay.lean`, `SumIntegralExpDecay.lean`).
2. Mathlib does **not** ship any Tauberian theorem (Wiener–Ikehara,
   Hardy–Littlewood, Karamata, Selberg–Delange, Post–Widder). The closest
   reference is the doc-comment in `PrimesInAP.lean` for
   `LFunctionResidueClassAux`.
3. Mathlib has **no analytic** saddle-point / steepest-descent lemma; the only
   `SaddlePoint` file is game-theoretic.
4. The specific `integrableOn_Ioi_exp_neg_half_div` style integrability called
   out in the brief is already covered by `integrable_exp_neg_mul_sq` with
   `b = 1/2`.

## 6. Recommendations for the next audit

- Build a thin `Mathlib/Bridges/LaplaceTools.lean` (locally) that wraps
  `mellin_eq_fourier` + `integrable_exp_neg_mul_sq` into reusable shapes
  (e.g. `integrableOn_Ioi_log_mul_exp_neg_sq`, `integrableOn_Ioi_pow_mul_exp_neg_sq`)
  without claiming any Tauberian conclusion. This is additive, not a relaxing
  of hypotheses.
- File a Mathlib upstream wishlist (separate from this audit) for:
  (a) one-sided Fourier multiplier regularity (needed by HL/Post–Widder);
  (b) a contour-shift / rectangle lemma (needed by Wiener–Ikehara and
      Selberg–Delange);
  (c) regularly varying functions (Karamata);
  (d) analytic saddle-point lemma (Wong §II).
- Do **not** promote a Phase-II Tauberian conclusion before the corresponding
  `blocked_on_mathlib_lemma` is either filled in or explicitly downgraded to
  `blocked_on_published_proof`.

---

**File path:** `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_MATHLIB_TAUBERIAN_AUDIT_20260917.md`

**Status:** additive audit document; no Lean declaration was added or modified.
`scripts/NSRTrustedBoundary.lean` does not require changes from this audit
because nothing new was promoted into the research tree.
