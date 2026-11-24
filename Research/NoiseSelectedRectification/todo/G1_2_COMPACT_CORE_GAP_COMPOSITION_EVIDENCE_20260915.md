# G1-2/G2 compact-core plus compact-gap composition evidence (2026-09-15)

Status: **conditional composition proved; its two ambient reassembly inputs
are not derived by the current compact-core APIs.**

`P2NSRSCompactCoreGapComposition.lean` proves two theorem-layer interfaces.

1. `exists_compactCore_union_compactGap_polynomial_control` assumes a literal
   compact ambient set `C`, a rectangle region `R`,
   `zeroFibre intersect C subset interior R`, and a moving omitted remainder
   `remainder epsilon subset C \\ interior R`.  Given an eventual actual
   posterior bound on `core`, it derives, for every `a > 0`,

   ```text
   posterior(core union remainder_epsilon)
     <= coreBound + tailConstant * epsilon^a
   ```

   and separately proves that the omitted remainder posterior mass tends to
   zero.  The tail is the existing compact residual-gap result; the new proof
   uses only posterior measure subadditivity and finite-noise probability.

2. `exists_compactAmbient_polynomial_control_of_core_remainder_cover` adds
   the explicit physical/ambient reassembly premise

   ```text
   C subset core union remainder_epsilon
   ```

   for every `epsilon`, and transfers the same bound to all of `C`.

The premises identify the exact outstanding work.  The finite local rectangle
theorem
`P2ActualCompactStratumCoreMass.exists_finset_actualPhysicalChargeRectangles_eventually_core_mass_le_sum`
controls an unnormalised integral on a literal compact stratum core at scale
`epsilon^q`; it does not produce the `hcore` posterior bound without a
same-rank full-evidence floor.  More fundamentally, its rectangles cover only
that literal core.  Neither this fact nor a compact zero-fibre cover supplies
the ambient inclusion `C subset core union remainder_epsilon`.  The region
inside `R` away from the selected core remains an unaccounted ambient set.

Thus this file does not claim G1-2/G2 closure.  A valid instantiation must
derive both a normalized core estimate and the displayed ambient reassembly
(or use a different ambient tail bound for every leftover region).

## Reproducible Lean evidence

From `/home/hugo/codes/noise-selected-rectification-lean`:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSCompactCoreGapComposition.lean
```

The replay exits zero.  Both printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`.
