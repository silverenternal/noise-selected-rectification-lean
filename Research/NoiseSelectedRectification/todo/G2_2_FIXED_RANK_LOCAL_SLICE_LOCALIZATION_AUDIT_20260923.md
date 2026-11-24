# G2-2 fixed-rank local-slice localization audit (2026-09-23)

## Question

Can a literal local actual zero slice, after intersection with a canonical
allocated cell, be put in the relative fixed-rank density-floor neighbourhood
`U` while retaining the Borel and Hausdorff-area inputs needed by G2-2?

## Kernel-checked result

`G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923.lean` proves:

1. A member `U ∈ 𝓝[s] x` contains `V ∩ s` for an ambient open `V` containing
   `x` (`exists_open_inter_subset_of_mem_nhdsWithin`).
2. For an arbitrary literal local/canonical zero intersection `A`, the set
   `A ∩ V ∩ {z | normalRank z = normalRank x}` lies in `U`.
3. If `A` is Borel, that rank-localized set is Borel. The proof uses the
   existing actual derivative-rank-level Borel theorem; a relative
   neighbourhood itself is never treated as an ambient Borel set.
4. The set retains the canonical allocated stratum-slice containment exactly.
   At an anchor which is in `A`, it also retains that anchor and hence is
   nonempty.
5. The final composition joins these facts to the positive local `G_q` floor.
   It leaves the Hausdorff-area identity for the *displayed restricted set* as
   an explicit downstream premise.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923.lean
```

passed on 2026-09-23. All printed declarations have only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## What cannot be claimed

There is no theorem that an unlocalized actual local slice has the anchor's
normal rank. `HasCleanStratumCompatibility` requires `C²` regularity and local
original-fibre recognition, but it does not make a declared stratum a
constant-rank set. Thus the rank intersection is necessary.

There is also no numerical Hausdorff-mass preservation under this shrink. In
the elementary counterexample `X = ℝ`, `s = univ`, `x = 0`,
`U = (-1,1)`, and `A = {0,2}`, any localized set contained in `U` omits `2`.
For `H^0`, the original set has mass `2` while the retained anchor-containing
part has mass `1`. The same issue occurs for positive-dimensional pieces that
extend outside the neighbourhood.

Accordingly the new theorem permits a fresh local area certificate for
`A ∩ V ∩ rankLevel`; it cannot reuse an identity or a positive lower area for
`A` without an explicit equality, null-complement, or area condition. This
remains an `in_progress` G2-2 interface, not an NSR-S conclusion.

## Next exact bridge

Use the existing ambient-ball actual-slice theorem with the Borel set
`A ∩ V ∩ rankLevel` after proving it is contained in that centre's certified
ball. This gives a new normal-Gram Hausdorff identity. To turn it into a strict
charge lower bound, prove separately that this restricted piece has positive
relevant Hausdorff mass (or supply a quantitative local lower-bound
hypothesis). Neither follows from anchor nonemptiness.
