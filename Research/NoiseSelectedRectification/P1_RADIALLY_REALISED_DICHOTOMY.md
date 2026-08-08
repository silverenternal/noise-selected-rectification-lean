# Realised complexity dichotomy for two Gaussian posteriors

**Status: trusted witness theorem; not the general P1 theorem and not a
novelty claim.**

`P1RadialComplexityDichotomy.lean` records a sharp positive/negative pair in
which every conclusion concerns an actual likelihood-normalized Gaussian
posterior, rather than a formal coefficient sequence.

## Positive witness

For the explicit planar radial-twist midpoint observation with a standard
Gaussian source, let `r_n` be the positive caustic radii, use the fixed radial
normal window `rho_n = 1/(8 r_n)`, and use the proved remainder field
`L_n = 200 r_n^3`. For every integer `q >= 0`, Lean proves

```text
sum_n r_n exp(-r_n^2 / 2)
  * (1 + rho_n^(-q) + L_n^q) < infinity.
```

The source `r_n` is the actual circle-length factor; no posterior coefficient
is inserted into the hypothesis. Independently, the full planar posterior
expectation for every bounded continuous test converges to a literal
probability measure: a countable mixture of normalized angular measures on
the physical caustic circles. The proof retains the source-tube union,
the non-tube complement, and the true positive denominator.

Formal entry point:
`radial_fixedAtlas_complexity_and_actual_posterior_limit`.

### Positive-refresh fixed-atlas refinement

The posterior-law calculation uses the actual OU-contracted centre.  The
fixed-atlas accounting now has a separate, sharper certificate for that same
positive-refresh object.  On `|h| <= 1/(8 r_n)`, the source Gaussian and
radial Jacobian are bounded by a constant times
`r_n exp(-r_n^2/2)`.  The actual contracted centre loses at most
`epsilon^2 * 17 r_n / 32` from the zero-refresh normal residual.  Lean then
integrates the resulting nonlinear likelihood and proves that the
source-weighted branch budgets are summable for every fixed nonnegative
`epsilon`.

This is a local-to-countable budget theorem, not a claim of a uniform
all-branch Gaussian profile: the shift relative to the Gaussian normal width
still depends on `epsilon r_n`.  Any general positive-refresh extension must
therefore use an explicit two-scale split rather than silently replacing the
contracted centre by the zero-refresh map.

### Actual-atlas mass bridge

`P1CountablePlanarTubeMass.lean` supplies the general countable
measure-theoretic step that a two-scale proof must use. It retains literal
chart images, derivatives, residuals, their **noise-indexed** ambient
likelihoods, their measurable chart-specific
tangential domains, and the global density. The tangential domain is not
silently set to `univ`: this is essential for a polar chart, which is only
injective on a fundamental angular domain. When images
overlap, it creates the measurable least-index allocation and proves that its
union is exactly the original atlas union; no raw overlapping masses are
silently added. The allocated global mass is bounded by the same intrinsic
Gaussian-tube budget. This resolves countable COV/overlap bookkeeping, but
not the radial theorem's remaining analytic task: a vanishing
positive-refresh tail remainder after the fixed/adaptive split.

The mass interface also indexes ambient likelihood by the positive refresh
`epsilon`. This repairs an important modelling boundary: it is invalid to
bound the masses of a fixed ambient density by a quantity that vanishes with
`epsilon`. The allocated-tail theorem now controls the actual, disjoint
global-density pieces after the finite head is removed.

`P1ActualPosteriorAssembly.lean` records the separate final reassembly
discipline: a full rescaled test numerator may be passed to countable
dominated convergence only after an eventual equality identifies it with the
literal chart sum plus its true complement. Its quotient theorem then requires
the independently calibrated nonzero full denominator. It is a guard against
selected-core normalization, not a substitute for the unproved tail and
complement estimates. Its quantitative quotient lemma exposes the precise
denominator-stability penalty that a fixed/adaptive remainder estimate must
meet, while its head/tail identity fixes the order in which a finite fixed
atlas and a uniform adaptive tail may be assembled.

`P1TwoScalePosteriorAssembly.lean` turns this decomposition into a genuine
limit theorem: choose the finite head from the limiting head and the uniform
allocated-tail budget, then take the positive-refresh limit while retaining
the complement. It remains a theorem schema until the radial/general
near-level complement estimate is provided; it does not certify that missing
geometry by an interface field.

## Negative witness

For the explicit smooth scalar escaping-forward map with integer clean fibre,
the local geometric coefficient is the actual Gaussian prior density divided
by the exact root slope. For every fixed-atlas radius field `rho_n > 0`, every
nonnegative remainder field, and every cover multiplicity at least one, Lean
proves divergence of

```text
sum_n [pi(n) / |F'(n)|] * overlap_n
  * (1 + rho_n^(-q) + remainder_n^q).
```

This is not merely a failure to find a majorant: along an explicit positive
noise sequence, the normalized posterior assigns eventually less than any
`eta > 0` mass to each fixed compact set. Thus it has no tight limiting
probability law on the source line along that schedule.

Formal entry point:
`escaping_fixedAtlas_complexity_failure_and_actual_nonTightness`.

## What the pair establishes

The pair shows that the proposed geometry is neither vacuous nor only an
artefact of a countable Tannery proof: it is finite in a noncompact,
countably stratified planar posterior with an ambient law limit, while its
failure is geometrically realized by a smooth Gaussian posterior with actual
mass escape. Both sides include the same five roles: Gaussian fibre weight,
normal scale, chart radius, remainder control, and overlap.

## What it does not establish

It does **not** prove that the displayed complexity is necessary or sufficient
for arbitrary nonlinear maps, mixed codimensions, or all countable clean
fibres. The outstanding general step remains deriving a countable measurable
tube atlas, the exact `pi / J` tangential mass bound, and a simultaneous
posterior-law estimate directly from the intrinsic hypotheses in
`P1_EXACT_THEOREM_TARGET.md`. The two witnesses also do not establish a
publication-level novelty claim; their final-statement comparison against the
asymptotic/co-area literature belongs to O4.

## Trusted dependencies

- `P1RadialFixedAtlasQuantitativeRemainder.lean` proves the literal positive
  complexity tail.
- `P1RadialLimitingMeasure.lean` proves the ambient posterior limit.
- `P1EscapingTubeComplexity.lean` proves the displayed-complexity obstruction.
- `P1EscapingPosteriorNonTightness.lean` proves actual normalized mass escape.
- `P1RadialComplexityDichotomy.lean` assembles only these already-proved
  facts; it contains no `sorry`, local axiom, or opaque declaration.
