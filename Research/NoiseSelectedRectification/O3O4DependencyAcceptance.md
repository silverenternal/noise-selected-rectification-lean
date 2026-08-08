# O3/O4 dependency and acceptance gate

Status: dependency record, 2026-08-05. This document does not claim an O3
terminal-dynamics theorem, an RLF, or a submission-ready result. It records
the exact objects that must exist after O2 before either O3 route can begin,
and the evidence that is presently available.

## Current boundary

O2 is the active C1 posterior-law route. Its outstanding task is not merely a
scalar normalization estimate: the proposed general result still needs an
intrinsic nonlinear normal-frame/coarea construction, a countable atlas and
overlap reassembly, a near-level complement estimate, a named posterior-law
topology, and a quantitative remainder. The existing finite-rank and radial
assemblies are supporting instances; they do not furnish those general inputs.

Consequently, no O3 terminal path limit can be inferred from the current O2
work. In particular, a fixed-positive-refresh AGS dynamic plan has a trace at
each fixed preterminal horizon only. It does not provide a joint
`refresh -> 0, T -> 1` limit.

Fixed-refresh RLF estimates may be studied independently as analytic support,
but they cannot count as completion of O3 or replace O2's posterior-law
theorem. The program dependency is therefore a claim boundary, not a false
assertion that every local RLF calculation logically depends on O2.

## O3 route A: terminal dynamic-plan limit

Before selecting this route, fix a sequence or net of physical parameters
`(c_i, T_i)` with `c_i -> 0`, `T_i < 1`, and `T_i -> 1`, and state one path
space, for example `C([0,1]; R^2)` after a specified constant extension from
`[0,T_i]`. The extension is an aid for compactness only; it cannot be treated
as a solution of the ODE after `T_i`.

The external theorem already fixed for each *individual* preterminal member
is Ambrosio--Gigli--Savaré (2005), Theorem 8.2.1, as documented in
[`RadialTwistDynamicPlanBoundary.md`](RadialTwistDynamicPlanBoundary.md). It
produces the dynamic plan only after the selected field, weak equation,
narrow continuity, and finite `L^2` moving-law action have been checked for
that fixed `(c_i,T_i)`.

To promote those individual plans to an O3 result, all of the following are
required and must be proved for the **actual full-branch field**:

1. A common action/compact-containment estimate for the path laws. A sufficient
   usable form is a uniform expected `H^1` action bound together with tight
   initial laws; it must be applied to the stated extended path space.
2. A two-parameter terminal remainder estimate. It must control the physical
   tail as `T_i -> 1` and the `c_i -> 0` error in the same named topology.
   Fixed-time convergence, an unadvected Eulerian estimate, or a bound whose
   integral diverges at the endpoint does not satisfy this item.
3. Identification of every subsequential path-law limit by the limiting weak
   continuity equation and its full posterior branch law. This requires a
   convergence statement for the nonlinear pairing, not merely convergence of
   normalizing constants or scalar source mass.
4. A theorem statement that says whether the conclusion is weak path-law
   convergence, convergence of time marginals, or an almost-everywhere path
   conclusion. A deterministic endpoint map is excluded unless the RLF route
   below has separately closed.

`EndpointODEStability.lean` and
`RadialTwistCharacteristicEndpointPromotion.lean` are valid conditional
endpoint bridges once their advected-envelope and integral-equation hypotheses
are supplied. `RadialTwistTerminalAdvectedEnvelope.lean` proves why pointwise
terminal convergence cannot replace the required common integrable envelope.
None of these files supplies items 1--3.

## O3 route B: sharp RLF classification

The exact external upgrade theorem is Ambrosio--Figalli,
*On Flows Associated to Sobolev Vector Fields in Wiener Spaces*, Theorem 1.2
(arXiv:0803.1359, pp. 2--3), with Definition 1.1 for the integral-equation
notion. The theorem and its exponents are fixed in
[`RadialTwistRLFHypotheses.md`](RadialTwistRLFHypotheses.md); no alternate RLF
criterion may be substituted after estimates have been chosen.

The theorem must be applied to the same jointly selected calibrated field on
one fixed `0 < c < 1`, `0 <= T < 1` cylinder and the standard Gaussian
reference measure. Its non-negotiable acceptance rows are:

| Ambrosio--Figalli requirement | Present evidence | Still required for O3 |
| --- | --- | --- |
| Borel representative | Fixed-refresh joint continuity and the M1/M2 selected field. | Show the exact representative used in every later row is the same Gaussian-a.e. field. |
| `L^1_t L^p(gamma)` velocity | `RadialTwistRLFTimeIntegrability.lean` compiles and gives product-space `L^2`/product-Bochner evidence. | Provide the exact Bochner-space formulation required by the chosen theorem, not just a slice statement. |
| `LD_H^q` and symmetric weak derivative | `RadialTwistPosteriorKernelObservationDerivative.lean` compiles and gives pointwise quotient-coordinate derivatives; local derivative certificates exist. | Derive a global Gaussian weak/symmetric derivative bound for the full quotient. Pointwise `fderiv` does not identify the weak derivative. |
| Gaussian divergence | `RadialTwistPosteriorFixedRefreshDerivativeTail.lean` compiles and reduces an `L^2` derivative premise to an `L^1` coordinate Gaussian-divergence conclusion. | Establish that premise, the distributional divergence identity, and the time/exponent requirement. |
| Negative-divergence exponential condition | No global estimate. | Prove the theorem's displayed exponential integrability with its required exponent. |
| Flow and M3-plan comparison | The fixed-positive-refresh AGS plan is documented externally. | After RLF existence and uniqueness, prove the induced path law agrees with the selected-plan object in the precise common setting. |

An O3 RLF result must additionally contain a sharpness statement for the
**actual posterior family**: a radial parameter or geometric threshold must
change the applicable conclusion. The generic oscillatory witness in
`RadialTwistRLFHypotheses.lean` is a logical warning only and cannot serve as
this sharpness result.

## O4 acceptance package

O4 may start only after one route above satisfies every row. Its minimum
package is:

1. one final theorem with all parameters, reference measures, topology, and
   exceptional-set quantifiers displayed;
2. a proof map labelling every component as Lean-checked, handwritten, or an
   exact external theorem application;
3. a real sharpness family and the theorem it falsifies when its hypothesis is
   weakened;
4. a theorem-level prior-art comparison against the **final** statement,
   including hypotheses and conclusion rather than keyword similarity;
5. an adversarial check that the proof never replaces the full posterior law
   by a selected inverse branch or turns a preterminal trace into a terminal
   map; and
6. an independently reproducible Lean build/trust report, explicitly limited
   to the formal declarations rather than external analysis or novelty.

Until those conditions hold, O4 has no journal, novelty, or venue conclusion.

## Local verification record

On 2026-08-05 the following current prerequisite modules compiled with
`lake env lean`:

```text
EndpointODEStability.lean
RadialTwistCharacteristicEndpointPromotion.lean
RadialTwistRLFTimeIntegrability.lean
RadialTwistPosteriorFixedRefreshDerivativeTail.lean
RadialTwistPosteriorKernelObservationDerivative.lean
```

This confirms that the listed conditional bridges and reductions are usable
Lean artifacts. It does not discharge any open O3 acceptance row.
