# N1/G2 uniform candidate product-strip evidence (2026-09-24)

## Scope

The only target set in this artifact is the prior- and noise-independent
`N1AffineUniformGlobalOwnedCOV20260924.affineUniformCandidateUnion`.  No
containment into the older `affineC1LivePhysicalCandidateUnion prior
hepsilon` is used.

## Lean artifact

`Research/NoiseSelectedRectification/N1AffineUniformCandidateProductStrip20260924.lean`

The first three steps are reused from
`N1AffineFixedCandidatePosteriorComplement20260924`; the new file does not
duplicate them.  The checked chain is:

1. The existing `isOpen_affineUniformCandidateUnion` proves the fixed union is open from
   the already proved openness of every uniform triple candidate.
2. The existing `affineTangentStandardGaussian_fixedCandidate_compl` combines the
   `H¹`-a.e. safe-core cross-image cover, tangent-Gaussian absolute
   continuity, and the proved safe-core inclusion in the fixed uniform union.
   Its complement has zero tangent Gaussian mass.
3. The existing `exists_compact_zeroFibreHead_fixedCandidate` applies inner
   regularity on the real horizontal pullback of the fixed open candidate
   union and maps the selected compact set back through the proved horizontal
   isometry.  For every real `eta > 0`, it returns compact `head`
   with both

   `head ⊆ affineSheetNSRSSkeleton.zeroFibre`

   and

   `head ⊆ affineUniformCandidateUnion`,

   while `affineTangentStandardGaussian headᶜ < ENNReal.ofReal eta`.
4. The new named wrapper around the generic compact/open thickening theorem
   supplies `delta > 0` with
   `thickening delta head ⊆ affineUniformCandidateUnion`.
5. The new exact coordinate calculation

   `dist (affineSheetGlobalProductCoordinateInv (a,t))
         (affineSheetGlobalProductCoordinateInv (0,t)) = |a|`

   identifies normal displacement with ambient Euclidean distance.  Hence
   every inverse-coordinate strip over `head` with normal radius `r < delta`
   lies in the same fixed candidate union.
6. `exists_gaussianLarge_compactHead_uniformProductStrip` packages the whole
   result and chooses the positive radius `r = delta / 2`.

There is no coordinate-norm obstruction: the displayed affine inverse is an
exact Euclidean coordinate swap, and the normal displacement has constant
one.

## Literal-correctness audit of the reused fixed-candidate middleware

- Its target is definitionally the same `affineUniformCandidateUnion`; it has
  no prior or noise parameter.
- Its full-mass proof uses the proved safe-core cross-image inclusion into
  that exact uniform union.
- Its compact head is the image of a compact subset of the real horizontal
  pullback, so the two stated inclusions into the zero fibre and uniform union
  are pointwise, not merely almost everywhere.
- Its tangent Gaussian complement calculation uses `Measure.map_apply` on
  the measurable compact-image complement and the injectivity of the proved
  horizontal isometry.
- Its later posterior theorem uses the generic compact/open thickening on
  that same head and same uniform union.  No occurrence of the older
  prior/epsilon-dependent candidate union appears in these statements.

## Verification

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineUniformCandidateProductStrip20260924.lean
```

The command exits successfully.  Printed theorem closures contain only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.
