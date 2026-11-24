# Phase 0 — submitted baseline and claim ledger

## 2026-09-24 evidence-status correction

The word `submitted` in this historical title identifies the frozen
JMAA-labelled package; it is not, by itself, evidence of a journal submission
event.  `00_01_GATE_EVIDENCE_AUDIT_20260924.md` and
`scripts/NSRPhase00_01Audit.py` verify that all five package files match commit
`2825f90077feeaa2dc9e02c40b3291dd60ff588a` byte for byte.  The current
repository contains no identified journal receipt, manuscript identifier,
confirmation page, confirmation email, or portal export.  Therefore package
identity is `passed`, while actual submission status is
`submission_unverified`.  This absence is only a local evidence boundary and
does not prove that no external submission occurred.

## Frozen result

The submitted manuscript proves, for the stated (C^3) profile class,

\[
\mu_{g,\varepsilon}\Rightarrow_{BL}
\frac{e^{-x^2/2}(1+g(x)^2)^{-1/2}\,dx\,\delta_0(dy)}
{\int e^{-s^2/2}(1+g(s)^2)^{-1/2}ds}.
\]

It also proves root-cell mass (O(\varepsilon^2)), sheet evidence of order
\(\varepsilon\), exterior exponential suppression, tightness, and a genuine
escaping-posterior counterexample.

## Acceptance gate G0

G0 passes only when:

- the exact submitted source and commit are archived;
- the JMAA version, supplementary files, and Lean files compile in a clean
  environment (or dependency failure is logged separately);
- every future draft labels the JMAA theorem as an existing result;
- no document calls the arbitrary noncompact/variable-codimension theorem,
  OU generator, Brenier convergence, RLF, or PDE selection a proved result.

## Required evidence

- `manuscript/submission_package/NoiseSelectedRectification_EN.md`
- `manuscript/P4_SUBMISSION_READINESS.md`
- `manuscript/submission/SUBMISSION_CHECKLIST.md`
- the exact source commit and reproducibility log

Failure at G0 stops all novelty expansion work.

## 2026-09-24 local R4 middleware registration

`R4CompactEnvelopeDomination20260924.lean` combines the registered compact
pointwise bounds and three-piece envelope.  For exactly `0<=L<=2` and
`α>=0`, it proves `|y|^α*h m n L y <= compactEnvelope m n α y` by the
exhaustive regions `y<-1`, `y∈[-1,3]`, and `y>3`.  With `m>0` and `n>0`, it
derives only integrability of this literal `|y|`-weighted kernel from the
registered integrable envelope.  It introduces no `H`, quotient, normalized
ratio, display, normalized law, TV, asymptotic, priority, or submission claim.
Records: `R4_COMPACT_ENVELOPE_DOMINATION_{BLUEPRINT,SEMANTIC_AUDIT,EVIDENCE}_20260924.md`.

`R4CompactPointwiseDomination20260924.lean` registers three separate literal
weighted-kernel comparisons: the central bound `|y|^α*h <= 3^α` on `[-1,3]`,
the left tail at `y<-1`, and the right tail at `y>3` with the denominator
`2*3^(2*n)`.  The declarations retain only their actual pointwise premises;
they introduce no global envelope `E`, integral, normalizer, quotient, or
ratio.  This is local R4 middleware and changes neither the frozen baseline
nor any 00→05 gate.  Records:
`R4_COMPACT_POINTWISE_DOMINATION_{BLUEPRINT,SEMANTIC_AUDIT,EVIDENCE}_20260924.md`.

## Current submission constraint

The active one-week Q2 paper-delivery plan, its theorem-strength gate, and
its primary-source priority gate are recorded in
[`06_one_week_q2_paper_sprint_20260914.md`](06_one_week_q2_paper_sprint_20260914.md).
It is a planning constraint, not evidence that a new theorem is novel or
submission-ready.

For the current week it is also the task-priority rule: newly opened atoms
must directly serve a manuscript theorem, complete proof, primary-source
non-subsumption audit, or reproducibility package. The full NSR-S/PDE/OU
programme may proceed only when it directly supplies one of those artifacts.

## 2026-09-24 local registration

`R4BranchAdaptedLeftWeightedTransformedProfileIntegrabilityAtom20260924`
registers one scoped analytic declaration: for `hm : 0 < m` and
`hα : 0 ≤ α`, the fixed left profile is integrable under
`volume.restrict (Ioi 0)`.  This local registration does not alter the frozen
result, its acceptance gate, or any parent claim.

`R4BranchAdaptedWeightedKernelIntegrability20260924` additionally registers
the literal full-line weighted-kernel premise needed by R4 halfline
reassembly: for `L>0`, `m>0`, `n>0`, and `α≥0`,
`y ↦ twoContactDistance L y ^ α * h m n L y` is Lebesgue integrable. This is
not display (13), nor a normalization or asymptotic claim.

`R4WeightedNumeratorEnvelope20260924` registers the resulting global
numerator-only envelope. It reassembles exactly on `Iic(L/2)` and `Ioi(L/2)`,
then uses kernel nonnegativity to bound the strict right integral by its
`Ici(L/2)` counterpart before applying the registered right transport. The
conclusion retains the two fixed-profile restricted integrals and exact scale
factors. It evaluates neither integral and makes no normalizer, quotient,
display-(13), probability, or asymptotic claim.

`R4BranchAdaptedWeightedScaleAlgebraAtom20260924` registers only the exact
positive-base scalar conversion of the existing branch factors
`s⁻¹*(s⁻¹)^α` to `L^(-(1+α)*(n/m))` on the left and
`L^(-(1+α)*(m/n))` on the right. Its accurate interface assumes only `L>0`:
the natural orders occur exclusively as defined real exponents. It supplies
no integral, profile, normalizer, ratio, display, or asymptotic claim.

### 2026-09-24 — R4 fixed-L normalized weighted-moment envelope — **passed, local ratio middleware only**

`R4FixedLNormalizedWeightedMomentEnvelope20260924` registers an explicit
two-root floor `D` at the same `m`, `n`, and `L` as literal `H m n L`. It
proves `D>0`, obtains `H>0` from `D<=H`, and combines the registered weighted
numerator envelope with the two full-line fixed-profile moment bounds. For
`m>0`, `n>0`, `L>=2`, and `α>=0`, it bounds the literal weighted moment
divided by `H` by the exact-scale full-profile envelope divided by `D`.

This is a fixed-`L` ratio envelope. It is not display (13) or (14), a uniform
rate, asymptotic statement, probability or normalized-law claim, priority
result, or an advance to the frozen submission baseline. It is registered in
`lakefile.lean` and `scripts/NSRTrustedBoundary.lean`. Records:
`R4_FIXED_L_NORMALIZED_WEIGHTED_MOMENT_ENVELOPE_{BLUEPRINT,SEMANTIC_AUDIT,EVIDENCE}_20260924.md`.
