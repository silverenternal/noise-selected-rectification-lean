# Pre-M4 manuscript gate

Status: no submission decision. This is a proof-package map for the exact
positive-refresh/preterminal result already supported by the record. It
separates that result from the zero-refresh theorem that would be needed for a
standalone pure-mathematics paper.

## Claim that is currently supportable

Fix a radial-twist parameter `kappa`, a refresh `c > 0`, and `0 <= T < 1`.
For the full Gaussian source law and the explicit full-branch posterior
quotient:

1. the quotient is a fixed-time version of the conditional barycentric
   velocity;
2. its clipped preterminal form is an explicit jointly Borel field with finite
   quadratic action against the actual moving observation laws;
3. those laws are narrowly continuous and solve the compactly-supported C1
   continuity equation; and
4. the documented external application of AGS (2005), Theorem 8.2.1, supplies
   a dynamic plan concentrated on AC2 paths, hence an almost-everywhere trace
   at the preterminal endpoint `T`.

This is a fixed-positive-refresh, preterminal theorem. It does not state a
jointly selected raw `condExp` version, a deterministic regular Lagrangian
flow, a `t=1` trace, or a zero-refresh limit.

## Proof package map

| Manuscript component | Exact evidence | Status |
| --- | --- | --- |
| Full-branch Bayes/Fubini calibration | `ScalarObservationDisintegration.lean`, `PosteriorVelocityBayesCalibration.lean` | Lean-checked |
| Explicit Borel field and action | `JointConditionalVelocityRepresentative.lean`, `CalibratedPosteriorAction.lean`, `PreterminalObservationLaw.lean` | Lean-checked |
| Nonlinear continuity equation | `NonlinearConditionalVelocityPairing.lean`, `PreterminalBorelWeakContinuity.lean`, `CompactlySupportedC1Bridge.lean`, `SeparableTimeSpaceCompactC1Bridge.lean` | Lean-checked for the stated test class |
| Dynamic plan and endpoint trace | `RadialTwistDynamicPlanBoundary.md`, `FiniteActionPathEndpoint.lean` | External AGS invocation plus Lean endpoint lemma |
| Midpoint countable small-refresh series | `RadialTwistMidpointSmallNoiseScalarMajorant.lean` | Lean-checked, but only the midpoint phase series |
| Arbitrary-preterminal kernel comparison | `RadialTwistPreterminalUniformKernelBridge.lean` | Lean-checked compact-source bridge |

## The only legitimate next main theorem

The intended M4 result must specify a topology and prove all of the following:

1. convergence of the **full** calibrated field as `c -> 0` at an identified
   preterminal regime, retaining all posterior branches;
2. a common scalar and vector integrability envelope that controls the
   noncompact source tail, not only a finite-energy truncation;
3. an explicit two-parameter argument separating `t <= 1-epsilon` from the
   terminal layer; and
4. an advected error bound sufficient to pass from field convergence to the
   dynamic-plan/path statement.

The midpoint Tannery theorem and the uniform compact-source kernel bridge are
genuine inputs to this result; neither is the result itself.

## Submission blockers

No pure-mathematics submission claim is allowed until all four M4 items above
are proved or the theorem is honestly narrowed to a result that is both
nontrivial and not subsumed by the theorem-level prior-art comparison. A later
deterministic-flow claim additionally requires the exact global
Ambrosio--Figalli hypotheses for this field. Generator, Brenier-selection, and
nonlinear-semigroup language remain second-paper material unless M6 supplies a
separate operator theorem with a remainder estimate and a fresh prior-art
comparison.

`THEOREM_LEVEL_PRIOR_ART_GATE.md` is authoritative for novelty language;
`todo.json` is authoritative for proof status. Lean certificates verify the
listed internal lemmas, not the external theorem invocation or novelty.
