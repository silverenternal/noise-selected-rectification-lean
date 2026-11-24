# G1-2 actual-slice joint-refinement image algebra — evidence (2026-09-24)

## Scope

`G1_2ActualSliceJointRefinementImage20260924.lean` supplies the image-side
half of the anchored/canonical joint-refinement middleware.  For an anchored
set `A i`, map `f`, and canonical piece `C k`, it proves exactly

```text
f '' (A i ∩ f ⁻¹' C k) = (f '' A i) ∩ C k.
```

Thus, under an explicit image-cover hypothesis, the countable refined images
reassemble to the old anchored image.  If that old image lies in a
caller-selected floor domain, every refined image remains in the same domain.

## Why this matters

The parameterized common-window constructor and its affine consumer already
provide a real `FloorRefinedAnchoredSliceAllocation` with exact slice images,
open positive floor domains, and global zero-fibre reassembly.  The new atom
shows that a future Borel canonical refinement preserves those **image-side**
equalities exactly; it does not merely partition tangent variables.

The statement deliberately does not choose a canonical family or claim that
one canonical child contains an entire old anchored child.  It needs an
explicit canonical image cover and produces cross-cells indexed by `(i,k)`.
Therefore it does not construct `AnchoredCanonicalSliceBridge`, canonical
nonescape, a canonical charge estimate, a tube, or any NSR-S/posterior claim.

## Checked declarations

- `image_jointCell_eq`
- `image_jointCell_subset_of_image_subset`
- `iUnion_image_jointCell_fixed_left_eq`
- `image_jointCell_subset_canonical`

## Focused verification

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G1_2ActualSliceJointRefinementImage20260924.lean
```

The printed axioms are standard Lean closure only (`propext`, optionally
`Classical.choice`, and `Quot.sound`).  The module is added to the registered
FlowA target and trusted-boundary import list; registered replay remains the
next verification gate.

## Registered replay

After registering the module, the full target replay passed:

```text
lake build FlowAArchitectureProofs   # 9,776 jobs
```

The trusted-boundary replay checked 14,232 VPSP declarations and passed with
no `sorry`, custom axiom, or opaque source.  Coverage was 535 cited / 1,126
local / 0 missing / 0 uncovered.  Snapshot:
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_actual_slice_joint_image.json`, SHA-256
`66497302a9c3e1ab3dc5c9ee946d6c5cf902ef117a4d7f18d496830a636b8d6a`.
