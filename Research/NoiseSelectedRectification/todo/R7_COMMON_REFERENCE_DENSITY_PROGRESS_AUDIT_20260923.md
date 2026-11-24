# R7 literal common-reference density closure audit (2026-09-23)

## Exact completed bridge

The two registered Lean modules

- `R7SelectedRootCommonReferenceDensity20260923.lean`
- `R7SelectedRootDensityPartition20260923.lean`

now close the previously open common-reference density bridge for the actual
scalar R7 full posterior and literal selected-head candidate.

The common reference is exactly

```lean
scalarPhysicalReferenceMeasure = volume.prod volume
```

and, for positive selected-head raw mass,

\[
p_{L,\beta}(z)=r_{L,\beta}(z)/Z_{L,\beta},\qquad
q_{L,\beta,n}(z)=\mathbf 1_{H_n}(z)
 r_{L,\beta}(z)/m_{L,\beta,n}.
\]

The candidate and full posterior are both proved to be `withDensity` measures
against this reference.  The partition module then proves, without a
coordinate-density premise,

\[
\int |p_{L,\beta}-q_{L,\beta,n}|\,d(\mathrm{volume}\times\mathrm{volume})
 =2\,\Pi_{L,\beta}(H_n^c),
\]

and consequently

\[
\operatorname{physicalDensityTV}(mathrm{volume}\times\mathrm{volume},p,q)
 =\Pi_{L,\beta}(H_n^c).
\]

Its proof contains the required literal atoms: raw head set-integral equals
named raw-head mass, `rawHeadMass ≤ globalNormalizer`, correct absolute-value
sign on the head, zero candidate off the head, integrability, and exact
head/complement reassembly.

## Critical-root endpoint

`R7SelectedRootDensityPartition20260923`
proves the actual density-TV convergence along the positive cutoff sequence:

```lean
tendsto_physicalDensityTV_scalarPhysicalPosterior_candidate_critical_succ_zero
```

It combines the exact TV equality with the already-proved literal posterior
omitted-head mass limit.  The statement uses `n + 1`, because the critical
root at natural index zero is the genuine degenerate cutoff with zero head
mass; no false conditional probability at that index is asserted.

## Verification

- focused module compilation: passed;
- `lake build FlowAArchitectureProofs`: passed, 9,736 jobs;
- all declarations printed by the module depend only on the standard trusted
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`.

## Distance terminology boundary

`physicalDensityTV` is the project definition

\[
\tfrac12\int |p-q|\,d\mu.
\]

The new theorem proves this **density-form** quantity exactly for the two
actual named probability measures and their common product-Lebesgue reference.
The project has not separately introduced Mathlib's supremum-over-events
formalization of setwise total variation, nor proved an equivalence theorem
between that separate convention and `physicalDensityTV`.  Accordingly the
registered conclusion is stated as convergence of the named density-form
functional, with its exact common-reference probability-density witness; this
audit does not silently replace it by an unformalized setwise-TV API.
