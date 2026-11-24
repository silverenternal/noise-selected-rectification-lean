# N1 periodic finite candidates: actual certificate evidence

The finite fundamental sheet core is covered by a finite head of **actual
least-grid canonical sheet sources** in
`N1PeriodicCanonicalFiniteCandidateSheetCover20260927.lean`.
`N1PeriodicFiniteWindowActualCertificate20260927.lean` keeps that head and
proves, for each finite set of two-period shifts, that one reciprocal-grid
index certifies the **complete** canonical COV predicate at all translated
candidate centres. The common index also gives a common inner ball inside
Mathlib's literal selected strict-IFT sources. This is an actual-object
statement, not a countermodel or a replacement chart.

The file also proves the exact all-shifts criterion:

```text
one complete grid certificate index works for every translated candidate
    ↔
the actual least valid grid indices along those candidate orbits are bounded.
```

The reverse implication uses monotonicity of the complete COV predicate in
both radius and Jacobian lower bound. The forward implication uses leastness
of the canonical index. Finite-window bounds do not yield an all-integer
bound without a further uniformity argument.

The selected-source part of the required uniformity is particularly
specific. In Mathlib's
`Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean`,
`HasStrictFDerivAt.approximates_deriv_on_open_nhds` (line 99) asserts that an
open approximating neighbourhood exists. Its `toOpenPartialHomeomorph`
definition (line 115) uses `Classical.choose` on that existence proof.
`N2PeriodicSelectedStrictIFTSource20260927.lean` proves that this very chosen
set is the source of the registered periodic rank-selected chart. The
available chosen-set specification gives centre membership and openness;
it contains no two-period translation law. The literal periodic forward map
and derivative symmetries in `N2PeriodicFullCertificateEquivariance20260927.lean`
therefore do not, by themselves, identify chosen sources at shifted centres.
No failure of Mathlib's actual choice is asserted.

Focused verification from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1PeriodicFiniteWindowActualCertificate20260927.lean
```

This passes. The four printed theorem axiom lists contain only `propext`,
`Classical.choice`, and `Quot.sound`; none contains `sorryAx`.
