# P1 certified physical-atlas theorem

Status: **Lean-certified narrowed theorem class; not an arbitrary clean-fibre
theorem.**

[`P1CertifiedPhysicalAtlasTheorem.lean`](P1CertifiedPhysicalAtlasTheorem.lean)
is the theorem-level bridge between the explicit periodic witness and the
still-open general P1 statement.

## Theorem class

`certifiedPhysicalAtlas_posteriorLaw_package` proves that a certified physical
atlas yields an actual bounded-Lipschitz posterior-law limit. Its finite laws
are not abstract quotients: they are `Measure.map` pushforwards of normalized
`withDensity` posterior probability measures.

The theorem requires the geometric data that O2 is still trying to derive
from nonlinear fibres:

1. a single-integral `G_q` certificate on literal allocated cells;
2. a normalized finite-noise posterior kernel with positive evidence;
3. a measurable physical tube allocation and cemetery complement;
4. a total tube-or-cemetery transport;
5. allocation trace reassembly on the base fibre;
6. local chart COV/DCT limits and denominator calibration.

Given those inputs, Lean derives:

1. every finite-noise pushed law is a probability measure;
2. bounded-Lipschitz convergence to the declared limit law;
3. summability of the allocated chart masses from the one geometric integral;
4. vanishing countable atlas tail.

For static atlas classes, `staticAtlasPhysicalTubeAllocation` and
`certifiedStaticAtlas_posteriorLaw_package` remove one more independent
input: the physical allocation is the certificate's canonical least-index
allocated atlas, and the cemetery is the literal complement of its union.
Thus a caller no longer has to supply a second allocation object duplicating
the same atlas data.

`certifiedStaticAtlas_denominator_tendsto_of_constant_reassembly` removes a
second avoidable duplication in the static case.  If the constant-one
observable has the same local chart limits, domination, cemetery decay, and
trace reassembly as the tests used by the posterior theorem, then the
finite-noise evidence convergence follows from the actual numerator
reassembly.  The theorem still needs the constant-observable local analytic
inputs and the nonzero limit condition; it no longer treats denominator
calibration as an unrelated external fact.

`certifiedStaticAtlas_denominator_calibration_package` is the standalone
calibration entry point: it returns both evidence convergence and denominator
nonvanishing from constant-one reassembly plus strict positivity of the
constant-one base coefficient integral.  This lets the paper proof cite
denominator calibration independently of the full posterior-law theorem.

`constantBaseCoefficient_integral_pos_of_support` and
`certifiedStaticAtlas_denominator_calibration_package_of_constant_support`
replace that scalar positivity input by the more geometric condition that
the constant-one base coefficient is almost everywhere nonnegative and has
positive support measure.  The support-mass version is therefore the cleaner
route for a future nonlinear fibre instantiation.

`constantBaseCoefficient_support_pos_of_live_set`,
`constantBaseCoefficient_integral_pos_of_live_set`, and
`certifiedStaticAtlas_denominator_calibration_package_of_constant_live_set`
push the same positivity gate one step closer to geometry.  A future O2
instantiation no longer needs to postulate that the whole support of the
constant-one coefficient has positive measure.  It can instead exhibit a
positive-measure live base set contained in that support; Lean then derives
support positivity, strict positivity of the base integral, evidence
convergence, and eventual denominator nonvanishing through the existing
support-mass route.
`constantBaseCoefficient_live_set_subset_support_of_pos`,
`constantBaseCoefficient_support_pos_of_positive_live_set`, and
`constantBaseCoefficient_integral_pos_of_positive_live_set` remove even that
support-inclusion burden from later proof text: pointwise strict positivity
of the constant-one coefficient on a positive-measure live region implies
the required support inclusion and strict denominator integral.
`certifiedStaticAtlas_posteriorLaw_package_of_constant_live_set` extends that
entry point to the full static posterior-law package: once the test-observable
local limits and trace identities are supplied, a live selected base region
is enough to obtain denominator calibration and bounded-Lipschitz
posterior-law convergence without separately naming support positivity.
`certifiedStaticAtlas_denominator_calibration_package_of_constant_positive_live_set`
and `certifiedStaticAtlas_posteriorLaw_package_of_constant_positive_live_set`
are the preferred proof endpoints for O2.  They consume pointwise strict
positivity on a positive-measure live region directly, so the handwritten
geometry proof no longer has to expose a separate support-inclusion argument.

`certifiedStaticAtlas_posteriorLaw_package_of_constant_reassembly` is the
preferred static entry point.  It combines the constant-one denominator
reassembly with positivity of the same base coefficient integral, so callers
do not separately provide either denominator convergence or a nonzero
denominator proof.  They still must prove the constant-observable local
limits, domination, cemetery decay, trace coefficient identities, and positive
base integral from the underlying geometry.
`certifiedStaticAtlas_posteriorLaw_package_of_constant_support` is the
corresponding support-mass entry point: denominator convergence, denominator
nonvanishing, and posterior-law convergence all follow from constant-one
reassembly plus nonnegative positive-support base mass.

`certifiedStaticAtlas_evidence_eventually_half_of_constant_reassembly` and
`certifiedStaticAtlas_evidence_eventually_half_of_constant_support` provide
the quotient-ready denominator margin.  They prove that the actual
finite-noise evidence is eventually larger than half of the limiting
constant-one coefficient integral, and hence eventually positive.  This
turns denominator calibration from a convergence/nonzero statement into a
usable small-noise floor for later posterior quotient estimates.
`certifiedStaticAtlas_evidence_eventually_half_of_constant_live_set` is the
matching live-set form: the same floor follows from a positive-measure live
base region contained in the constant-one support.
`certifiedStaticAtlas_evidence_eventually_half_of_constant_positive_live_set`
is the direct geometric-entry version, with support inclusion derived from
pointwise positivity on the live region.

`certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_support`
composes that floor with the quantitative quotient estimate in
`P1ActualPosteriorAssembly`.  After a future nonlinear instantiation supplies
actual numerator and denominator remainders, the normalized observable error
bound follows without adding a new denominator-floor hypothesis.
`certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_live_set`
is the corresponding geometric-entry version.
`certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_positive_live_set`
is the preferred form when the nonlinear geometry proves a strictly positive
live region.

`certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_support_error_bounds`
is the convergence-level form.  If those actual numerator and denominator
remainders tend to zero, the normalized posterior observable converges to its
declared quotient limit.  This is the current endpoint of the static
support-mass quotient chain.
`certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_live_set_error_bounds`
is now the preferred endpoint for O2: after local/test reassembly and actual
remainders are derived, a live selected base region is enough to close the
quotient convergence.
`certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_positive_live_set_error_bounds`
is the final positive-live-set version: it consumes the strict-positive live
region directly and derives all support/denominator conditioning internally.

`certifiedPhysicalAtlas_tail_and_complement_package` separately records that
the same certificate derives both the allocated-tail control and the literal
outside-likelihood decay. This keeps chart-tail and exterior-escape control
as separate mathematical mechanisms.

## Why this matters

This is the first clean narrowed P1 theorem class in the Lean tree. It removes
three weak proof habits from the route:

1. no independent branchwise `Summable` envelope;
2. no proxy complement mass;
3. no postulated finite-noise posterior law identity;
4. no duplicated static physical-allocation input once an atlas certificate
   exists;
5. no separate static denominator proof when the constant-one observable has
   already been reassembled through the same certified atlas;
6. no separate static nonzero denominator proof once the constant-one base
   coefficient integral is proved strictly positive;
7. no separate scalar positivity proof when nonnegative positive-support base
   mass is available.
8. no repeated quotient-side denominator-floor proof once static evidence
   calibration and live-set positivity are available.
9. no separate normalized-observable quotient-error gate once numerator and
   denominator remainders have been proved for the actual posterior and the
   live-set positivity gate is supplied.
10. no separate quotient-convergence proof once those actual remainders have
    been proved to vanish.
11. no direct positive-support-mass postulate for the full static posterior
    package once a positive-measure live base set inside the constant-one
    coefficient support is exhibited.
12. no manual support-inclusion proof once the constant-one coefficient is
    proved strictly positive on that live base set.

The theorem is therefore broad enough to be a real proof target: any future
nonlinear fibre class that supplies the certified atlas inputs immediately
inherits a posterior-law theorem.

## Boundary

This file still does not construct the certified atlas from arbitrary
clean-stratum hypotheses. It does not prove the Hausdorff/coarea
disintegration, normal trace, or cross-stratum incidence estimate for general
`F`. Those remain the genuine O2 geometric obligations.

The current publication route is consequently:

1. use the periodic theorem package as the concrete positive witness;
2. use the escaping non-tight posterior as sharpness;
3. use this certified-atlas theorem as the narrowed general theorem class;
4. either instantiate the certified atlas for a broader intrinsic class, or
   honestly submit the result as a conditional theorem plus formalized
   nontrivial examples and sharpness.
