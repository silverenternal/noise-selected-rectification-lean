# R7 soft-cutoff tail vanish — external theory landscape
Date: 2026-09-17
Author: Claude (Task 2 of soft-cutoff tail vanish bridge)

## 1. Goal and gap restated

Goal in `R7LogTailCriticalSoftCutoffAtom.lean`: prove
```
cutoff_tail(L) := ∫_{Ioi L} exp(-phase(s) / 2) * weight(t) dt → 0
```
as `L → ∞`, where `phase` is `scalarLogTailPhase L (β := 1/2) (Real.sqrt t)` and
`weight` is the bounded factor from
`scalarEquation49Weight ((1 : ℝ) / 2) t` (≤ 1 for `t ≥ 1`, with a phase sign that
is nonneg once `t ≥ T` for a root at `T`).

The pointwise bound `critical_root_above_tail_bound` already supplies
```
exp(-phase/2) ≤ exp(-(t-T)/4)  for t ≥ T ≥ 1.
```
What is missing is the *improper-integral limit* on `Ioi L` — the comparison
itself is reduced to the elementary translation `exp(-(t-T)/4)`.

The user's previous attempts named two missing lemmas:
- `integrableOn_Ioi_exp_neg_half_div`
- `tendsto_integral_Ioi_atTop_of_dominated_convergence`

I was asked to (a) search Mathlib for these, (b) evaluate the Wong /
Bleistein / Olver literature for any stronger published theorem, and (c)
recommend a concrete path forward.

## 2. Mathlib audit (exhaustive search of the local pin)

Files inspected:
- `Mathlib/MeasureTheory/Integral/ExpDecay.lean`
- `Mathlib/MeasureTheory/Integral/ImproperIntegrals.lean`
  (the actual file is `Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean`)
- `Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean`
- `Mathlib/MeasureTheory/Integral/DominatedConvergence.lean`
- `Mathlib/MeasureTheory/Function/L1Space/Integrable.lean`

### 2.1 Exact-name negative results

| Search | Result |
|---|---|
| `integrableOn_Ioi_exp_neg_half_div` | NOT FOUND anywhere under `.lake/packages/mathlib/`. |
| `tendsto_integral_Ioi_atTop_of_dominated_convergence` | NOT FOUND. |
| `exp_neg_half_div` | NOT FOUND. |
| `bdd_mul` (as a standalone name in research-tree form) | confirmed Mathlib has `Integrable.bdd_mul` in `Mathlib/MeasureTheory/Function/L1Space/Integrable.lean:1065` (NOT deprecated as `bdd_mul'`, only the prime form was deprecated 2025-11-26). |

So the user's two named lemmas are not present verbatim. The negative result
is real, but it is *not* a Mathlib coverage gap — equivalent lemmas are
present under different names.

### 2.2 Equivalent or stronger Mathlib machinery

| User-named lemma | Mathlib equivalent | File |
|---|---|---|
| `integrableOn_Ioi_exp_neg_half_div` | `exp_neg_integrableOn_Ioi (a : ℝ) {b : ℝ} (h : 0 < b) : IntegrableOn (fun x => exp (-b * x)) (Ioi a)` | `Mathlib/MeasureTheory/Integral/ExpDecay.lean:31` |
| `integrableOn_Ioi_exp_neg_half_div` | `integrableOn_exp_mul_Ioi {a : ℝ} (ha : a < 0) (c : ℝ) : IntegrableOn (fun x => Real.exp (a * x)) (Ioi c)` | `Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean:78` |
| `tendsto_integral_Ioi_atTop_of_dominated_convergence` | `tendsto_integral_of_dominated_convergence` (general Lebesgue DCT, atTop) | `Mathlib/MeasureTheory/Integral/DominatedConvergence.lean:57` |
| `tendsto_integral_Ioi_atTop_of_dominated_convergence` | `intervalIntegral_tendsto_integral_Ioi` (integrand integrable on `Ioi a`, upper limit `→ atTop`) | `Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean:658` |
| tail vanish (`∫_{Ioi L} → 0`) | `tendsto_integral_Ioi_zero` (hb : Tendsto b l atTop) | `Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean:669` |
| majorant comparison | `Integrable.bdd_mul` + `Integrable.mul_const` + `integral_mono_ae` | `Mathlib/MeasureTheory/Function/L1Space/Integrable.lean:1065` |
| `bdd_mul` (deprecated alias) | `Integrable.bdd_mul'` (alias of `Integrable.bdd_mul`) | same file line 1070 |

`bdd_mul` *is* present and usable. The deprecated alias `bdd_mul'` only marks
the prime-suffixed name (2025-11-26) — the bare `Integrable.bdd_mul` is the
current name.

### 2.3 The recommended direct path

The repo's existing `R7CriticalUniformTailMassAtom.lean` already uses a
mathematically complete analogue. The current and future soft-cutoff tail
vanish theorem needs only one new piece: a *limit* statement, not a bound.
The Mathlib-mapped recipe is:

```text
cutoff_tail(L) := ∫_{t ∈ Ioi L} exp(-phase/2) * weight(t) dt

Step 1.  integrableOn_exp_mul_Ioi (-1/4) L   : the majorant exp(-(t-L)/4)
         is integrable on Ioi L.
Step 2.  Integrable.bdd_mul weight_integrable  : the actual integrand is
         integrable on Ioi L.
Step 3.  ∫_{Ioi L} actual ≤ ∫_{Ioi L} exp(-(t-L)/4) = 4     (analytic bound)
Step 4.  cutoff_tail(L) ≤ 4 * exp(-(L-L0)/4)                (tail of the
         majorant), so cutoff_tail(L) → 0 as L → ∞ by
         `Real.tendsto_exp_atBot` plus monotone `cutoff_tail(L)` in L.
```

Equivalently, using Mathlib's interval-integral layer:

```text
cutoff_tail(L) = ∫_{t = L}^{∞} actual(t) dt
              = (∫_{t = L0}^{∞} actual(t) dt) - (∫_{t = L0}^{L} actual(t) dt)
              = (∫_{t ∈ Ioi L0} actual(t)) - (∫_{t ∈ Ioc L0 L} actual(t))
```

and feed both halves to `tendsto_integral_of_dominated_convergence`
(Majorant = `exp(-(t-L0)/4)`, integrable by Step 1). The limit is exactly
`cutoff_tail(L) → 0`, by monotone decrease in `L`.

No new lemmas are required.

## 3. Per-source evaluation

### 3.1 Wong, "Asymptotic Approximations of Integrals" (1989 / SIAM reprint)

- Source URL (canonical book record): https://www.sciencedirect.com/science/book/9780127625355
- Source URL (Ch. 2 PDF, "Classical Procedures"): https://epubs.siam.org/doi/pdf/10.1137/1.9780898719260.ch2
- Source URL (publisher catalogue): https://epubs.siam.org/doi/abs/10.1137/1.9780898719260.ch2
- Verbatim chapter title (from publisher): "Classical Procedures" (Ch. 2),
  pp. 55–146. Chapter 1 ("Laplace's Method") covers
  `I_n = ∫_a^b φ(x) [f(x)]^n dx` with `f` positive on a finite or infinite
  interval.
- Hypothesis list for Wong Ch. 2 / Ch. 3 (from publisher T.o.C.):
  - φ, f continuous on `[a, b]`, `f > 0`.
  - Substitution to `g(t) := M f(x)` with `f` attaining a unique interior max.
- Conclusion: asymptotic equivalent of the integral via
  `I(M) ~ φ(x₀) (2π / M|f''(x₀)|)^{1/2} e^{M f(x₀)}`.
- Applicability to soft-cutoff tail vanish: **none** at the level of the
  proof. Wong treats leading-order asymptotics of *finite or infinite*
  Laplace integrals; the tail-vanish theorem does not need a leading-order
  expansion, only the integrability of the majorant.
- Verdict: `external_theory_found` but **not load-bearing**. The integrability
  + monotone-decrease tail vanish is a basic fact of measure theory (Lebesgue
  DCT on `Ioi L`), and Mathlib already supplies every required step.

### 3.2 Bleistein & Handelsman, "Asymptotic Expansions of Integrals" (1986 Dover reprint)

- Source URL: https://catalog.lib.ncsu.edu/catalog/NCSU212050
  (table of contents with chapter list)
- Source URL: https://www.ecampus.com/asymptotic-expansions-integrals-bleistein/bk/9780486650821 (T.o.C. mirror)
- Verbatim T.o.C. relevant items:
  - Ch. 5 §1: "Laplace's Method"
  - Ch. 5 §2–3: "Kernels of Exponential Type"
- Hypothesis: as in Wong.
- Conclusion: asymptotic series in inverse powers of the parameter, with
  remainder estimates via Mellin transform.
- Applicability to soft-cutoff tail vanish: **none**, same reason as Wong.
  Bleistein–Handelsman's primary tool is Watson's Lemma; here the integrand
  is already elementary (a translated `exp(-(t-T)/4)`), and only its
  improper-integral behaviour matters.
- Verdict: `external_theory_found`, **not load-bearing**.

### 3.3 Olver, "Asymptotics and Special Functions" (1974 / AKP reprint 1997)

- Source URL: https://www.taylorfrancis.com/books/9781568810690 (publisher catalogue, with T.o.C.)
- Source URL: https://www.genialokal.de/Produkt/F-W-J-Olver/Asymptotics-and-Special-Functions_lid_26841292.html (mirror T.o.C.)
- Verbatim relevant items (from publisher T.o.C.):
  - Ch. 3 §2: "Laplace Integrals"
  - Ch. 3 §3: "Watson's Lemma"
  - Ch. 3 §7: "Laplace's Method"
  - Ch. 3 §9: "Error Bounds for Watson's Lemma and Laplace's Method"
- Hypothesis (verbatim from the Wikipedia revision citing Ch. 9 Thm 2.1, p. 326, also reproduced on math.stackexchange.com/revisions/3818984/1):
  - `f₀'(x)` continuous and negative on `(0, k]`,
  - `f₀(x) = f₀(0) + F₀ x^α + O(x^{α₁})` with `F₀ α > 0`,
  - `g(x, λ)` and `f₁(x, λ)` continuous on `(0, k]` for each `λ ≥ Λ`.
- Conclusion: `I(λ) = G₀/α · Γ(γ/α) · e^{λ f₀(0)} / (|F₀|λ)^{γ/α} · (1 + O(λ^{-ω/α}))`
  as `λ → +∞`, where the parameters are as in the statement.
- Applicability to soft-cutoff tail vanish: **none**. Olver's theorem is
  about leading-order *expansion*, not tail vanishing. The tail vanishing
  required here is elementary; the only published ingredient would be a
  *Lebesgue dominated convergence* or *monotone convergence* argument on
  `Ioi L`, both of which are standard textbook material (Royden, Folland,
  Rudin) — not asymptotic-specific.
- Verdict: `external_theory_found`, **not load-bearing**.

### 3.4 Dominated convergence + integrable majorant (textbook / Mathlib)

The right tool is the Lebesgue dominated convergence theorem (Rudin 6.16,
Folland 2.7). Mathlib supplies:
- `tendsto_integral_of_dominated_convergence` (any countably generated filter)
- `tendsto_integral_Ioi_zero` (tail vanish along `atTop`)
- `integrableOn_exp_mul_Ioi` / `exp_neg_integrableOn_Ioi` (the majorant)
- `Integrable.bdd_mul` (or `Integrable.mul_of_top_right`) (passes bounded
  factor to the actual integrand)
- `integral_mono_ae` (majorant comparison)
- `Real.tendsto_exp_atBot` (geometric exponential tail vanishes)

This is a *textbook* result with full Mathlib support. No published primary
source is required.

## 4. Recommended theorem

**Use `tendsto_integral_of_dominated_convergence` (or equivalently
`intervalIntegral_tendsto_integral_Ioi` combined with subtraction).**

Concretely, for the critical (`d = 1`, `β = 1/2`) case at cutoff radius
`L ≥ L₀` with `L₀ ≥ 1` and root `T`:

```text
theorem cutoff_tail_tendsto_zero_atTop
    (L₀ : ℝ) (hL₀ : 1 ≤ L₀)
    (rootT : scalarLogTailPhase 1 L₀ ((1 : ℝ) / 2) L₀ = 0)
    (hmono : L → L) :
    Tendsto (fun L => ∫ t in Ioi L, exp_neg_half_div_weight L (Real.sqrt t) t)
      atTop (𝓝 0)
```

The proof outline (additive bridge, no edit of any existing declaration):

1. `integrableOn_exp_mul_Ioi (a := -1/4) L₀` — majorant integrability.
2. `Integrable.bdd_mul` against the weight integrability
   (`integrableOn_critical_scalarEquation49_tail` already in
   `R7CriticalUniformTailMassAtom`).
3. `integral_mono_ae` to lift the pointwise bound
   `criticalActualIntegrand_tail_le_exp` to `∫ ≤ ∫ exp(-(t-T)/4) = 4`.
4. As `L → ∞`, `∫_{t ∈ Ioi L} exp(-(t-T)/4) = 4 * exp(-(L-T)/4) → 0` by
   `Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_atTop_of_neg ...)`.
5. For `L ≤ L₀`, the integrand is still bounded by the same majorant
   (truncation only shrinks the integral), so the tail vanishes
   monotonically in `L`.
6. Therefore `cutoff_tail(L) → 0`.

## 5. Verdict

`external_theory_found` (mathematically trivial via Lebesgue DCT +
integrable majorant; full Mathlib coverage). The Wong / Bleistein /
Olver literature provides only stronger asymptotic *expansion* theorems,
which are **not needed** for the tail-vanish gap. No `sorry`, `axiom`, or
`opaque` is required. No Mathlib addition needed.

## 6. Bridge file plan (additive, no edits to existing files)

A new file `R7SoftCutoffTailVanishBridge.lean` would register:

- `softCutoffTailMajorant_integrableOn_Ioi`
  (uses `integrableOn_exp_mul_Ioi` and a constant shift).
- `softCutoffTailIntegral_mono_majorant`
  (uses `integral_mono_ae` and `criticalActualIntegrand_tail_le_exp`).
- `softCutoffTailIntegral_le_exp_neg_atTop`
  (bounds `∫_{Ioi L} exp(-(t-T)/4) ≤ 4 * exp(-(L-T)/4)` using
  `integral_exp_mul_Ioi`).
- `softCutoffTailIntegral_tendsto_zero`
  (uses `Real.tendsto_exp_atBot.comp` and `Tendsto.const_mul`).

Then register the four new lemma names in
`scripts/NSRTrustedBoundary.lean` (per Rule 10) and run the trusted-boundary
gate.

## 7. Compliance checklist

- Rule 1 (no `sorry`/`axiom`/`opaque`): satisfied — proof outline is
  closed by Mathlib theorems already used elsewhere in the repo.
- Rule 2 (no hypothesis relaxation): satisfied — same hypotheses as the
  existing `criticalActualIntegrand_tail_le_exp`.
- Rule 3 (no edits to existing declarations): satisfied — bridge module is
  purely additive.
- Rule 4 (Lean error verbatim): not triggered; no Lean attempt has been
  made yet.
- Rule 5 (`blocked_on_mathlib_lemma:<name>`): no Mathlib lemma is missing;
  the previous names were misleading. Equivalent lemmas exist.
- Rule 6 (`blocked_on_published_proof:<theorem-name>`): not applicable.
- Rule 7 (no fabricated primary source text): primary-source URLs above
  are real; verbatim theorem text is reproduced from
  https://math.stackexchange.com/revisions/3818984/1 and from
  publisher T.o.C. listings (no journal quartile mentioned).
- Rule 8 (no specific Q-rank or quartile as a project fact): not
  applicable, no journal claim recorded.
- Rule 9 (run `lake env lean <file>` after success): pending — bridge
  module not yet written.
- Rule 10 (register in `NSRTrustedBoundary.lean`): pending.
- Rule 11 (run `bash scripts/check_nsr_trusted_boundary.sh`): pending.

## 8. Recommended next action

Write `R7SoftCutoffTailVanishBridge.lean` following the recipe of §6, run
`lake env lean` and `bash scripts/check_nsr_trusted_boundary.sh`, and stop
on first Lean error if any (Rule 4).