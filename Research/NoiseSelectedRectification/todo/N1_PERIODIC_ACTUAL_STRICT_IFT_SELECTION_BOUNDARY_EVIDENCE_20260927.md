# Actual periodic strict-IFT selection boundary

`N1PeriodicFiniteWindowActualCertificate20260927.lean` proves that a single
complete original canonical COV certificate works along every integer
translate of a finite candidate head **if and only if** the actual least
reciprocal-grid indices on those orbits are bounded. The available periodic
forward-map and derivative equalities do not establish that bound.

The source field is an exact dependency. `N2PeriodicSelectedStrictIFTSource20260927.lean`
identifies the registered rank-selected chart source with
`Classical.choose` applied to Mathlib's
`HasStrictFDerivAt.approximates_deriv_on_open_nhds`. The latter theorem
specifies an open set containing the centre on which the exact chart
coordinate function approximates its invertible derivative. It does not
specify how that set changes when the centre is translated.

`N1PeriodicActualStrictIFTAdmissibleShrinking20260927.lean` tests that
dependency on the **actual periodic strict-IFT data**. At each translated
sheet centre it intersects Mathlib's chosen source with a ball of radius
`1/(n+1)`. The resulting set is open, contains the centre, and satisfies
`ApproximatesLinearOn` for the actual `periodicSelectedImplicitData.prodFun`
and its actual Fréchet derivative, by restriction of the chosen-set proof.
These admissible witnesses have no positive common inner radius. Thus the
open approximation witness specification cannot force the orbit-wide
uniform source condition even for this exact map. The proof does **not**
claim that Mathlib's selected `Classical.choose` sets are small, and these
restricted witnesses are **not** the registered canonical chart sources.

`N1PeriodicStrictIFTWitnessSelectionBoundary20260927.lean` supplies a
simpler independent check: the identity map has a strict invertible
derivative at every two-shift, and its shrinking open source balls satisfy
the full `ApproximatesLinearOn` predicate with zero approximation error.

Focused checks from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1PeriodicActualStrictIFTAdmissibleShrinking20260927.lean
lake env lean Research/NoiseSelectedRectification/N1PeriodicStrictIFTWitnessSelectionBoundary20260927.lean
```

Both pass, and all printed theorem axiom lists exclude `sorryAx`. The
remaining positive route is a separate theorem about Mathlib's **selected**
source field along the finite candidate orbits, or a direct bound on the
actual least-grid indices that includes every field of the complete COV
certificate. An explicit replacement chart or another admissible IFT
witness does not prove membership in the original selected source.
