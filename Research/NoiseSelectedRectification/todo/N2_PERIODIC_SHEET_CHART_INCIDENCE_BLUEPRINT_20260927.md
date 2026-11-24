# Literal periodic sheet chart: prior transport and one-time incidence (2026-09-27)

Status: the scoped result is proved in
`N2PeriodicSheetCanonicalIncidenceCharge20260927.lean`; focused Lean and
axiom checks passed. The four audited declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

The physical normal/tangent chart `χ(z)=((planeToPair z).2,(planeToPair z).1)`
is global. The periodic standard Gaussian prior is definitionally the same
Euclidean Gaussian density as the affine calibration's prior; hence its
pushforward by `χ` is exactly `gaussianReal 0 1 ⊗ gaussianReal 0 1`.
No Jacobian or multiplicity hypothesis is needed for this chart.

Use the **actual periodic canonical raw sources** pulled into this chart,
and their least-index disjointification, without choosing a new allocation.
The existing compact-core theorem shows that these sources cover the whole
sheet zero section and that a finite selected head absorbs a normal tube
over any compact tangent interval.

Define the *sheet-zero* owner-incidence trace by intersecting the pulled-back
canonical boundary-owner trace with `{0}×ℝ`. Its entire tail incidence tube
can then be charged once using the common-frame theorem, with the verified
normal Gaussian density ceiling and tangent Gaussian tightness. This is a
physical prior-mass result for the same selected cells.

It is **not yet** the full canonical periodic incidence charge: the actual
boundary-owner trace also contains isolated zeroes at normal coordinate
`1`, so it is not contained in the sheet zero section. Likewise, projecting
a point in an isolated-root-centred source vertically to the sheet need not
preserve that source. A full near-sheet residual-sublevel localization must
either exclude those sources by a proved small-scale separation or charge
their isolated incidence separately. The affine disk proof cannot simply be
copied to all periodic canonical sources.

The file makes this obstruction formal: some full canonical boundary-owner
trace contains an isolated zero with sheet-normal coordinate `1`. Therefore
the complete trace fails the `Z_n ⊆ {0}×ℝ` premise of the common-frame
rank-one charge. The proved small coefficient applies to the sheet-zero
intersection of that same trace and those same selected cells. It has not
been promoted to a full periodic incidence or likelihood-tail estimate.
