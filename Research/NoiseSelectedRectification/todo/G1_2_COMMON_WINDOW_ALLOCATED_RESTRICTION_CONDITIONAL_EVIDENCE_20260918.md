# G1-2 common-window restriction bridge (conditional)

The new atom `G1_2CommonWindowAllocatedRestrictionConditional.lean` is
kernel-checked with only the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).  It proves the following exact statement.

Let `C` be a measurable coordinate window, `coordinate : T → Q` continuous,
and let `actual : T → X` agree on `C` with a continuous local inverse.  For
sets `A Z B : Set X`, assume the explicit allocation certificate

```text
A ∩ Z = B,
MeasurableSet B,
B ⊆ actual '' (coordinate ⁻¹' C).
```

Then

```text
A ∩ Z = actual '' (coordinate ⁻¹' C ∩ actual ⁻¹' B).
```

The proof is a direct rewrite by `borel_subset_actualImage_pullback`; no
allocation, fibre, or chart facts are inferred.

For the NSR-S application, instantiate `A` with
`nearLevelAllocatedRectanglePiece ... i`, `Z` with `data.zeroFibre`, and
`B` with the intended physical base.  The existing theorem
`canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction`
supplies the set-theoretic identity

```text
canonicalOwnedPhysicalBase data (nearLevelAllocatedRectanglePiece ... i)
  = A ∩ Z,
```

but the missing premise remains an equality of that restriction with a
single fixed-source window image (or an equivalent certificate that it is a
Borel subset of that image).  The common-window lemmas alone provide neither
`A ∩ Z = B` nor the image-subset inclusion for a general allocated piece.

Validation from repository root:

```sh
lake env lean Research/NoiseSelectedRectification/G1_2CommonWindowAllocatedRestrictionConditional.lean
```

The file is deliberately not added to `lakefile.lean` or
`NSRTrustedBoundary.lean` in this retry, per the parent-gate audit policy.

