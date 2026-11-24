# G3 finite-noise energy derivative domination

Status: implemented and kernel-checked. Supporting result only; G3 remains blocked.

## Target and proof graph

For a finite nonzero reference measure and fixed positive noise, derive the
integrability and strict positivity of the evidence from measurable nonnegative
energy. If the temporal energy derivative has a locally uniform integrable
envelope `A`, prove the likelihood derivative is bounded by `A / (2 ε²)`.
Feed these derived facts to the existing finite-noise centered-source theorem.
The resulting normalized observable is differentiable and therefore continuous
at the chosen time without assuming evidence positivity or likelihood-derivative
domination separately.

1. `E ≥ 0` and `ε > 0` imply `0 < exp(-E/(2ε²)) ≤ 1`.
2. Finite reference measure gives integrability; nonzero measure gives strictly
   positive evidence by `integral_exp_pos`.
3. The chain-rule factor and `|∂t E| ≤ A` give the integrable derivative envelope.
4. Apply `hasDerivAt_normalizedEnergyLikelihood_centered`; infer continuity.

## Scope and acceptance

The energy and its derivative are still explicit measurable inputs with local
time control. This does not prove a bound uniform as noise tends to zero, a
global posterior curve, the singular limiting source, or the NSR-S weak PDE.
No G3/G4 gate promotion is justified. Accept after focused Lean build and
`#print axioms` (standard logical axioms only).

Intended source: `P3FiniteNoiseEnergyDomination.lean`.
