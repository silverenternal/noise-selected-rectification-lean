# G2-2 affine canonical first-child neighbourhood semantic audit (2026-09-24)

## Disposition

**Semantic and kernel disposition: passed at the stated local scope.**  The
final area certificate uses one literal retained allocation `R`, its literal
label-zero centre, one selected cell determined by the returned `δ`, anchored
index `i = 0`, and canonical index `k = 0`.  The proof does not equate the
centre of a previously or independently constructed anchored allocation with
the canonical source base.  It constructs a new retained allocation after
front-loading that exact base at enumeration index zero.

**Strict workflow registration disposition: promotable.**  The blueprint
`G2_2_AFFINE_CANONICAL_FIRST_CHILD_NEIGHBORHOOD_BLUEPRINT_20260924.md`
now records the exact Lean-facing hypotheses and conclusions of
`exists_affineCommonWindowRetainedAllocation_center_zero`,
`exists_affineCommonWindowRetainedAllocation_firstCanonicalChild_local`, and
`exists_aligned_labelZero_firstCanonicalChild_areaCertificate`, together with
their dependency edges, literal object-sharing requirement, and non-claims.
The documentation gate required by `TAO_WORKFLOW_ALIGNMENT_20260912.md` is
therefore closed.  No change to the Lean proof was required.

## Literal object trace

The canonical side is literal throughout.

1. `affineCanonicalFirstBase hnonescape hne` abbreviates
   `nearLevelCanonicalAllocationBase ... hnonescape hne 0`; it is not a fresh
   point selected from a union cover.
2. `affineCanonicalFirstBase_mem_source` places that same term in
   `nearLevelCanonicalAllocationSource ... hnonescape hne 0`.
3. At index zero, `disjointifyCover` removes no earlier source.  Hence
   `affineCanonicalChild_zero_eq_source_inter_zeroFibre` identifies the
   literal canonical child zero with that open source intersected with the
   literal affine zero fibre.
4. Openness and membership therefore give
   `affineCanonicalChild ... 0 ∈ nhdsWithin (affineCanonicalFirstBase ...)
   zeroFibre`.  This step uses no inference from countable-union coverage.
5. `affineCanonicalFirstZeroFibreBase` merely adds the zero-fibre subtype
   proof to the same underlying point.  The conversion of the exported label
   to `()` is valid because the affine stratum label type is `Unit`; it does
   not alter the point or allocation index.

The anchored side is deliberately reconstructed.  The helper
`exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre_center_zero`
defines a new enumeration by

```lean
centers 0       = x₀
centers (n + 1) = old n.
```

It then disjointifies this new source family.  Coverage is preserved because
the old family occurs in the tail; measurability, pairwise disjointness, and
source containment are reproved for the new family.  In
`exists_affineCommonWindowRetainedAllocation_center_zero`, every dependent
object is rebuilt from these `centers`: ambient cells, tangent cells, floor
domains, the continuous allocation `A`, area reassembly, the first-cell
neighbourhood, and common inverse windows.  Thus the conclusion

```lean
R.A.allocation.anchored.center 0 = x₀
```

is definitional data from the new producer plus `centers 0 = x₀`; it is not
an asserted equality about the independently selected allocation exported by
an older existence theorem.

## Final certificate coherence

In `exists_affineCommonWindowRetainedAllocation_firstCanonicalChild_local`,
the prescribed `x₀` is exactly
`affineCanonicalFirstZeroFibreBase hnonescape hne`.  Rewriting by the returned
centre equality transports the already proved canonical neighbourhood fact
to the centre of that same newly constructed `R`.

The final theorem then calls
`AffineCommonWindowRetainedAllocation.exists_labelZero_areaCertificate` once,
with exactly

```lean
P = R
i = 0
k = 0
hlocal = the neighbourhood at R.A.allocation.anchored.center 0.
```

That call returns `r`, `c`, `δ`, a common certified window `H`, and a
same-cross-image certificate `C` together.  Their types establish the
following literal sharing.

| object | common term in the final conclusion |
|---|---|
| allocation | `R.A` in both `H` and `C` |
| anchored index | `0` in both `H` and `C` |
| canonical index | `0`, passed as `k` to the closure and retained by `C` |
| centre | `R.A.allocation.anchored.center 0` in the selected-cell expression and in the zero-slice map underlying `C` |
| cell | `affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (R.A.allocation.anchored.center 0 : Plane)) δ` |
| nonescape witness | the caller's same `hnonescape` in the canonical child and `C` |
| nonempty witness | `affineSheet_zeroFibre_nonempty` in both the local bridge invocation and `C` |

There is no independently anchored centre hidden behind a coercion or a
proof-irrelevant witness.  The only centre rewrite is the explicit equality
returned by the prescribed-centre producer.

## Strength and non-claims

The proved statements are not stronger than their constructions support.
The arbitrary prescribed-centre producer is stronger than the single
canonical-base instance needed downstream, but its proof genuinely rebuilds
the complete allocation for every zero-fibre point.

The final theorem is also materially narrower than a global
anchored-to-canonical refinement theorem.  It proves existence of one shrunk
selected footprint whose actual zero-slice image lies in canonical child
zero, packaged as `AffineSameCrossImageAreaCertificate`.  It does **not**
prove that the whole first anchored ambient cell or tangent cell equals, or is
contained in, canonical child zero.  It does not identify the old concrete
retained allocation with the newly constructed one, and it does not supply a
bridge for an arbitrary retained allocation.  The explicit centre equality
is used internally but is not a field of the final existential conclusion;
downstream consumers receive the same-child area certificate itself.

The downstream normal-tube consumer can use such a certificate without an
object mismatch: its `A`, `cell`, `i`, and `k` parameters are all fields of the
certificate type.  This audit does not claim the additional density, normal
weight, tail, posterior, or whole-fibre hypotheses required by that consumer.

## Focused kernel replay and trusted boundary

Run from `/home/hugo/codes/noise-selected-rectification-lean`:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineLabelZeroCanonicalChildLocalization20260924.lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineRetainedAllocationAreaClosure20260924.lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineCanonicalFirstChildNeighborhood20260924.lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineCertifiedNormalTubeChargeClosure20260924.lean
```

All four commands completed successfully on 2026-09-24.  The target file's
seven `#print axioms` checks, the upstream localization and closure checks,
and the downstream certificate-consumer check reported only the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`.  The audited target
had SHA-256
`d58cf263aa5a71700760faf86fa443eb47277fdc8b78d58d8a2c7df3f2b745e0`.
After blueprint synchronization, a fresh
`lake build Research.NoiseSelectedRectification.G2_2AffineCanonicalFirstChildNeighborhood20260924`
also completed successfully with 8,959 jobs and the same trusted boundary.

## Promotion conclusion

The named blueprint, kernel evidence, trusted-boundary evidence, and semantic
object-identity audit are synchronized.  This module is registerable at the
local scope stated above.  Registration must preserve the recorded non-claims
and must not upgrade any wider G2, density, tail, posterior, or whole-fibre
row.
