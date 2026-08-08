# P1 final concrete-route proof package

Status: **completed, deliberately narrow theorem route; no broad novelty or
submission claim is licensed by this package alone.**

This is the final audit record for the selected P1 route.  It fixes the
mathematical object that has actually been proved, identifies the sharpness
result using an actual posterior, separates it from the unproved general
clean-fibre programme, and records the exact reason that terminal ODE/RLF
claims are not included.

## Final theorem

The Lean entry point is
`P1ConcreteRouteClosure.concrete_nonproper_posterior_route` in
[`P1ConcreteRouteClosure.lean`](P1ConcreteRouteClosure.lean).  It joins three
independent, explicit Gaussian-residual posterior statements:

1. For
   \(F(x,y)=(y\sin(\pi x),y(y-1))\), the exact zero fibre is the noncompact
   codimension-one sheet \(y=0\) together with the countable codimension-two
   set \((n,1)\), \(n\in\mathbb Z\).  The *normalized full posterior* selects
   the sheet and converges in bounded-Lipschitz topology both after collapsed
   normal rescaling and in the original ambient space.
2. A separate radial countable-circle posterior has the literal Euclidean
   \(\pi/J\) coefficient, a derived fixed-atlas complexity budget, and an
   ambient posterior-law limit.
3. For the smooth escaping scalar posterior, every genuine fixed-atlas
   complexity budget of the stated type diverges and actual posterior mass
   escapes every compact set along an explicit positive-noise sequence.

The three clauses are intentionally not advertised as a universal
necessary-and-sufficient criterion.  They establish a concrete positive
mixed-codimension phenomenon plus a genuine sharpness obstruction, without
replacing finite-noise measures by branch-label proxies.

## Proof map

| Obligation | Checked evidence | What it proves |
| --- | --- | --- |
| Exact fibre, local geometry, literal allocation | `P1PeriodicMixedCodimensionWitness.lean`, `P1PeriodicMixedCodimensionPhysicalAllocation.lean` | The countable geometry and its physical cells are derived from the map. |
| Global complement and branch control | `P1PeriodicMixedCodimensionGaussianTail.lean`, `P1PeriodicMixedCodimensionSelection.lean` | The isolated family and cemetery are negligible relative to real sheet evidence. |
| Posterior law | `P1PeriodicMixedCodimensionRescaledSheet.lean`, `P1PeriodicMixedCodimensionFullRescaledLaw.lean`, `P1PeriodicMixedCodimensionAmbientLaw.lean` | Actual probability measures converge; de-rescaling is handled directly, not by an invalid fixed-map shortcut. |
| Positive geometric accounting | `P1RadialFixedAtlasQuantitativeRemainder.lean`, `P1RadialLiteralCoareaCoefficient.lean`, `P1RadialComplexityDichotomy.lean` | A noncompact countable family realizes the \(\pi/J\), radius, normal-scale and remainder accounting. |
| Sharpness | `P1EscapingPosteriorModel.lean`, `P1EscapingPosteriorNonTightness.lean`, `P1EscapingTubeComplexity.lean` | Failure of a global budget is reflected by normalized posterior non-tightness, not merely failed dominated convergence. |

The trusted boundary is reproducible from the Lean project root:

```bash
lake env lean Research/NoiseSelectedRectification/P1ConcreteRouteClosure.lean
lake env lean scripts/NSRTrustedBoundary.lean
```

The first command reports only the standard Lean logical axioms
`propext`, `Classical.choice`, and `Quot.sound`; the second checks all loaded
`VPSP` declarations transitively and rejects `sorry`, user axioms, or opaque
shortcuts.

## Scope disposition for O0–O4

- **O0:** passed.  The exact claim and nearest-comparator matrix are in
  `P1_EXACT_THEOREM_TARGET.md`, `P1_PRIOR_ART_COMPARATOR_MATRIX.md`, and
  `P1_THEOREM_NUMBER_PRIOR_ART_MATRIX_20260806.md`.
- **O1:** passed.  The radial positive case and the escaping actual-posterior
  obstruction give the required discriminating pair.
- **O2:** passed only for the **selected concrete route** above.  Every
  geometry, allocation, global tail, evidence normalization and law statement
  in that route comes from the displayed maps and their actual likelihoods.
  The arbitrary countably clean-fibre theorem remains a future extension,
  not a hidden hypothesis of this result.
- **O3:** deliberately not selected.  The final theorem is static posterior
  asymptotics; it neither needs nor implies a terminal dynamic plan or a
  regular Lagrangian flow.  `O3O4DependencyAcceptance.md` records why the
  current fixed-refresh dynamic infrastructure cannot be promoted to such a
  theorem.  This is a scope decision, not a negative theorem about all flows.
- **O4:** this document, the trusted boundary, the exact theorem entry point,
  the sharpness proof, and the theorem-level comparison form the complete
  referee-facing package for the narrowed route.

## Literature exclusion and honest publication decision

The nearest verified comparators are regular coarea/Fixman posterior limits,
regular-manifold lifting, one-graph geometric Laplace expansions, countable
maxima Laplace asymptotics, and asymptotic-set integrals.  Their
theorem-by-theorem hypotheses and mismatch tables are retained in
`P1_THEOREM_NUMBER_PRIOR_ART_MATRIX_20260806.md`; the source links and source
scope are checked there rather than inferred from keywords.

The hostile review also checked Ievlev's July 2026 preprint *Laplace
Asymptotics near Stratified Minimum Sets* (arXiv:2608.02626), specifically
Assumptions 2.1/2.3 and Theorem 3.23.  It treats a compact, finite
stratification after a finite adapted normal-cell disintegration and exterior
separation are supplied.  That does not subsume the present noncompact,
countably branched posterior-law witness, but it makes any future theorem
that simply assumes finite adapted cells or tightness untenable as an
original claim.  It is an additional reason that this package records **no
standalone novelty or submission claim**.

The route is not currently claimed to be independently publishable as a
standalone pure-mathematics article: a single explicit positive map together
with an escaping example is a strong certified witness package, but may be
regarded as an example construction unless the general nonproper
variable-codimension theorem is completed.  The package is nevertheless
submission-grade in the narrower sense that a referee can reproduce every
formal claim, identify every nonformal boundary, and see that no standard
coarea or dynamic-plan statement is being rebranded as new.

## Explicit nonclaims and next mathematical step

This package does not prove a measurable normal frame for arbitrary
nonlinear fibres, a global nonlinear coarea/disintegration theorem, an
intrinsic general `G_q` condition, a universal trace/incidence theorem,
terminal ODE convergence, RLF existence, a Brenier selection, or any
pharmacological performance claim.

The only responsible way to widen it is the general O2 programme preserved
in [`P1_EXACT_THEOREM_TARGET.md`](P1_EXACT_THEOREM_TARGET.md): derive the
atlas, normal traces, cross-stratum incidence and near-level complement from
a named intrinsic nonlinear class, then re-run the comparator table against
that final statement.  It must not be widened by adding `Summable`, a tail
bound, a coarea disintegration, or a terminal-flow conclusion as an unproved
input.
