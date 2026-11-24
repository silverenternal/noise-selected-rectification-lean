# G1 Barbe source audit (2026-09-12)

This note is a theorem-scope audit, not a priority claim.

## Source identity

- X. Barbe, *Approximation of Integrals over Asymptotic Sets with Applications to Probability*, arXiv:math/0312132.
- Source archive: `https://export.arxiv.org/src/math/0312132`.
- Downloaded archive SHA-256: `99f6392ab2413e9e021eb6e946a6d54df952493260ef3d2ccfeed4d4df2b2422`.
- Theorem 5.1 and Corollary 5.3 were located in the extracted `ch5.tex` source.

## Scope checked

Theorem 5.1 assumes a family of asymptotic sets `A`, a fixed-dimensional
`dominating manifold D_A`, normal-flow projection/cover conditions, quadratic
approximation and distortion controls, thickness/exit-time conditions, and
integrable tail hypotheses. The theorem gives a one-term asymptotic formula
for an integral over `A`; Corollary 5.3 gives a related normalized asymptotic
under its additional assumptions. The regime is a moving set with
`I(A) -> infinity`, not a fixed-fibre small-noise posterior.

## Four implication checks against NSR-S

1. **NSR-S implies Barbe hypotheses: no in general.** NSR-S does not provide a
   moving asymptotic-set family, one fixed-dimensional dominating manifold, or
   Barbe's normal-flow conditions.
2. **Barbe hypotheses imply NSR-S hypotheses: no.** Barbe's supplied moving-set
   geometry does not derive a literal residual fibre allocation, variable
   codimension competition, or intrinsic `G_q` budget.
3. **Barbe conclusion implies NSR-S posterior law: no.** Its conclusion concerns
   scalar integral asymptotics/conditional rescaling in a different limit
   regime, not an ambient bounded-Lipschitz posterior mixture.
4. **NSR-S conclusion implies Barbe conclusion: no in general.** NSR-S does
   not assume the moving-set and dominating-manifold hypotheses required by
   Theorem 5.1.

## G1 consequence

Barbe is an analytic technique comparator only. This source audit does not
close the `G_q` non-equivalence proof; G1-1 and G1-2 remain `in_progress`.
