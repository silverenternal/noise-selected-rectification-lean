# Original periodic canonical nonescape: restricted source transport gate

The new Lean file `N2PeriodicCanonicalLowResidualTransportCriterion20260927.lean`
proves an equivalence for the literal `HasCanonicalNearLevelNonescape` and the
literal least reciprocal-grid `canonicalPhysicalRegion`. The exact condition
needed after the compact-core residual gap is backward source transport only
for points whose residual is below one common positive threshold and whose
two-shift translate lies in `periodicFundamentalCompactCore`. The theorem
`canonical_nonescape_iff_low_residual_core_source_transport` checks both
directions. It assumes neither the desired nonescape in its forward producer
direction nor periodicity of the selected strict-IFT source.
`arbitrarily_small_escape_has_canonical_compact_translate` gives the
contrapositive witness: any failure of nonescape yields arbitrarily small
residual points outside the actual region whose compact-core translates
belong to that same region.

This does **not** discharge the original nonescape obligation: no theorem
establishes the restricted backward transport for the actual selected-source
union. `N1PeriodicCanonicalFiniteCertificateTransport20260927.lean` transports
a finite compact-core sheet cover under complete certificates at every
translated candidate center. Those complete certificates include membership
of a fixed-radius ball in each independently `Classical.choose`-selected
strict-IFT source. The existing finite-window certificate theorem covers
each finite shift set, but does not yield one radius across the infinite
orbit. The formula-level forward and derivative periodicity therefore do not
close the source-side premise. The abstract shrinking-source countermodel
shows why pointwise openness alone cannot supply it; it makes no assertion
that the literal chosen sources shrink.

Focused check:

`lake env lean Research/NoiseSelectedRectification/N2PeriodicCanonicalLowResidualTransportCriterion20260927.lean`

passed. All three new theorem axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`.

Registered in `lakefile.lean` and the trusted-boundary import list. The
registered module build passed (8,759 jobs); `todo.json` parsed successfully;
the transitive trusted-boundary check covered 20,227 `VPSP` declarations.
