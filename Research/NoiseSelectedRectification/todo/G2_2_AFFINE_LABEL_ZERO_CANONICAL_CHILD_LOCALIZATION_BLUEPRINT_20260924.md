# G2-2 affine label-zero canonical-child localization blueprint

**State:** proved as a conditional local middleware atom; unconditional
canonical-child incidence remains blocked by the missing relative-neighbourhood
property.

## Exact target

Keep the literal affine allocation `A`, anchored label `0`, actual slice map,
selected physical square, inverse window, area window, and canonical child
index `k`.  Starting from a common certified selected square, prove

```text
actualZeroSlice(center 0) '' footprint(square δ')
  ⊆ affineCanonicalChild hnonescape hne k
```

after changing only the positive square radius from `δ` to `δ' ≤ δ`.

## Minimal hypothesis

The required child must be a relative neighbourhood of the same anchored
centre in the literal zero fibre:

```text
affineCanonicalChild hnonescape hne k ∈ 𝓝[zeroFibre] center₀.
```

This hypothesis is strictly local.  It neither asks for a one-child bridge on
the entire anchored tangent cell nor replaces the canonical family.

## Proof atoms

1. Name the exact stronger output hidden in the existing common-window proof:
   the footprint's actual-slice image lies in the zero-fibre part of the same
   physical selected square.
2. Represent the relative neighbourhood by an ambient open set `V` with
   `V ∩ zeroFibre ⊆ child k`.
3. Use the explicit affine global coordinate to shrink only `δ` until the
   whole physical square lies in `V`.
4. Retain every field of the selected-square criterion and area certificate by
   set monotonicity.
5. Compose the exact image containment with `V ∩ zeroFibre ⊆ child k`, then
   instantiate the existing same-cross-image area certificate.

## Non-goals

The atom does not choose `k` from union coverage, prove that any canonical
child is relatively open, construct `hnonescape`, or establish a bridge for a
whole anchored cell.  It proves no tail, posterior, NSR-S, novelty, or priority
claim.

