# G1-2 fixed-source zero-fibre area atom (2026-09-19)

Status: **proved conditional local atom; parent gate remains `in_progress`.**

The trusted module `G1_2FixedSourceZeroFibreAreaAtom20260919.lean` proves
`exists_fixed_source_zero_fibre_pullback_and_owned_area`. Given a Borel set
`B`, an explicit zero-fibre certificate `B ⊆ data.zeroFibre`, a measurable
tangent cell, and the exact image certificate
`B = actualZeroSlice data hclean x '' cell`, it proves:

* the tangent pullback through an explicit fixed chart window is measurable;
* re-imaging that pullback is exactly `B`;
* `canonicalOwnedPhysicalBase data B = B`;
* the Hausdorff measure of `B` equals the checked normal-Gram area integral on
  `cell`.

The theorem deliberately keeps the source-window radius/target containment,
local chart agreement, and `B`-to-window image containment as hypotheses. It
does not claim that NSR-S allocation constructs those certificates, and does
not prove a global coarea or allocation reassembly.

Validation from the Lake root:

```text
lake build Research.NoiseSelectedRectification.G1_2FixedSourceZeroFibreAreaAtom20260919
lake env lean Research/NoiseSelectedRectification/scripts/NSRTrustedBoundary.lean
```

The module uses only `propext`, `Classical.choice`, and `Quot.sound`.
