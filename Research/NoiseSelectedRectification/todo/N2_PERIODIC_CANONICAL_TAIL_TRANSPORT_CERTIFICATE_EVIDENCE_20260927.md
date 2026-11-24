# Periodic original canonical tail-transport certificate

`N2PeriodicCanonicalTailTransportCertificate20260927.lean` retains the literal
least reciprocal-grid `canonicalPhysicalRegion` and the original periodic
`NSRSFibreSkeleton`. It defines `HasTailLowResidualCoreSourceTransport`: there
are a horizontal cutoff `R` and positive residual threshold `δ` such that,
for `R < |(planeToPair x).1|` and `‖residual x‖ < δ`, membership of a two-shift
translate in both the fundamental compact core and the actual canonical
region implies membership of `x` in that same region.

The checked theorem
`canonical_nonescape_iff_tail_low_residual_core_source_transport` says this
tail certificate is **equivalent** to original canonical
`HasCanonicalNearLevelNonescape`. The forward implication restricts the
existing global transport criterion. The reverse implication uses the
previously proved actual-escape localization: failure of global transport
would yield an escape past the certificate's cutoff and below its threshold.
Compact residual gaps already cover bounded horizontal slabs.

`not_tail_transport_iff_arbitrarily_far_actual_source_escape` makes the
failure case exact. For every real `R` and `δ > 0`, there is a point beyond
the horizontal slab with residual below `δ`, outside the actual canonical
region, while one two-shift translate lies in the fixed compact core and
inside the actual region. This equivalence does **not** construct such an
escape without assuming transport failure.

`tail_transport_forces_uniform_sheet_and_isolated_root_neighborhoods` links
the certificate to the N1 necessary geometry: one positive radius covers the
entire sheet strip and root-centred balls at all isolated integer roots in
the original union. This is a union-level statement; it does not bound each
individual `Classical.choose` strict-IFT source or the least-grid indices.

This module narrows the open source question to the noncompact horizontal
tail. Deterministic periodicity of the forward map and inverse germs alone
does not prove transport of independently selected strict-IFT source
neighborhoods. The original `hnonescape` premise remains open, and N2 remains
in progress.

Validation from the project root:

```text
lake env lean Research/NoiseSelectedRectification/N2PeriodicCanonicalTailTransportCertificate20260927.lean
lake build Research.NoiseSelectedRectification.N2PeriodicCanonicalTailTransportCertificate20260927
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused compile and registered module build succeed. The transitive
trusted-boundary traversal reports 20,831 checked `VPSP` declarations. All
three printed declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`; the new module contains no `sorry`, project `axiom`, or `opaque`
declaration. `todo.json` parses and the scoped diff whitespace check passes.
