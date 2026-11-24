# Periodic canonical nonescape: compact-core reduction

The literal residual is continuous and its zero fibre lies in the open, actual
least reciprocal-grid canonical physical region. Consequently every compact
set `K` has a positive residual barrier outside that region. The new Lean
theorems `compact_core_residual_gap` and
`periodic_compact_core_canonical_gap` prove this without a uniform chart
radius or a phase-band coverage assumption.

`compact_core_gap_globalizes_under_source_equivariance` is a checked abstract
gluing theorem: a compact fundamental-domain representative for every point,
residual invariance, and backward invariance of the actual open source union
suffice for one global residual level. It keeps the last two invariance
properties distinct.

To obtain global `HasCanonicalNearLevelNonescape`, choose a compact fundamental
rectangle, for example `0 ≤ s ≤ 2`, `-1/4 ≤ y ≤ 5/4`. The existing literal
vertical-band lemma puts every sufficiently low-residual point into the
height interval. An integer two-shift moves its horizontal coordinate into
the fundamental interval; the residual is invariant by the proved
`periodicMixedForward_two_shift` lemma. The compact-core theorem then puts the
shifted point in the canonical region. **The remaining indispensable step**
is invariance of the *actual canonical source union* under the same shift.
The fixed rectangle's compactness and the integer-shift interval lemma are
now themselves checked in Lean.

Formula-level periodicity and derivative periodicity alone do not prove this:
the source uses a least reciprocal-grid index and a selected strict-IFT
source, whose sizes can in principle vary among translated roots. The Lean
`shrinkingPeriodicSource_has_no_uniform_radius` countermodel documents this
logical gap. A valid closure can prove either (a) translation equivariance of
the complete selected COV certificate, including strict-IFT source and
ownership fields, or (b) direct uniform grid certificates on the two-periodic
fundamental family. The phase-band coverage implication currently in the
producer must remain conditional until one of these is supplied.

The related `N2PeriodicSelectedCompactCoreSourceTube20260927` finite-head
theorem assumes `hnonescape` when constructing its selected allocation. It
cannot serve as an input to prove that same hypothesis.

Validation: targeted `lake build
Research.NoiseSelectedRectification.N2PeriodicCanonicalNonescapeProducer20260927`
passed (8751 jobs). All new theorem `#print axioms` outputs contain only
`propext`, `Classical.choice`, and `Quot.sound`. The module was already
registered in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.
