# Affine canonical compact-core coverage without nonescape

`HasCanonicalNearLevelNonescape` says one positive residual band across the
entire noncompact affine sheet lies in the actual canonical physical region.
The existing `G2_2AffineSheetCanonicalNonescapeBridge20260923` reduces this
to a uniform complete reciprocal-grid certificate. The audit
`N2_AFFINE_CANONICAL_NONESCAPE_SELECTOR_AUDIT_20260926` identifies the missing
field: fixed-radius containment in the **selected** strict-IFT source at every
sheet point. That source is an opaque `Classical.choose` neighborhood. The
existing countermodel shows pointwise openness does not imply a uniform band.

A valid independent intermediate theorem needs no `hnonescape`: for each
compact tangent set `K`, the zero section `{0}×K` is covered by actual
canonical Euclidean source balls because every zero-fibre point belongs to
the canonical physical region. Compactness chooses a finite set of original
canonical source indices. Openness of their finite union and the tube lemma
then give a positive normal thickness `δ(K)` covered by that finite source
head. The indices are literal `CanonicalSourceIndex` elements, not the later
near-level allocation indices (which require `hnonescape` to exist).

This compact-core result cannot by itself prove global nonescape: `δ(K)` can
shrink as `K` exhausts the noncompact tangent line. The next required
quantitative interface remains either a uniform selected strict-IFT source
radius, or direct coverage of one full residual strip by the actual canonical
region. Prove the finite-head result in Lean, then print axioms. Do not infer
an unconditional `HasCanonicalNearLevelNonescape` from it.

Blueprint written before Lean. Completed in
`N2AffineCanonicalCompactCoreWithoutNonescape20260927.lean`:
`affine_zeroLine_subset_rawCanonicalPhysicalSources` and
`exists_finite_rawCanonical_source_tube_of_compact` prove exact original
source coverage and finite compact-core thickness with **no** `hnonescape`.
`affine_canonical_nonescape_iff_uniform_physical_strip` formalizes the global
missing quantifier as an equivalence. Focused `lake env lean` passes; all
three `#print axioms` declarations use only `propext`, `Classical.choice`,
and `Quot.sound`.

The existing `G2_2AffineCanonicalCertificateSourceTransport20260924` already
proves full reciprocal-grid certificate transport equivalent to selected
strict-IFT source-ball transport, and derives nonescape from that transport.
Its opaque chosen source is the exact remaining sufficient interface; the
new compact-core theorem does not imply it. The existing shrinking-source
countermodel refutes inference from only pointwise openness and centre
membership, without asserting that the actual chosen sources shrink.
No unconditional canonical nonescape theorem is claimed.
