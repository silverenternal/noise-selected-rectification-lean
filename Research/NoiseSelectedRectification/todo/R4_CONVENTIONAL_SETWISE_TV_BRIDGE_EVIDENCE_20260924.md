# R4 conventional setwise-TV bridge evidence — 2026-09-24

## Lean source

`Research/NoiseSelectedRectification/R4ConventionalSetwiseTVBridge20260924.lean`

The source proves reusable atoms for the event upper bound, the positive-set
maximizer, the `IsGreatest`/`sSup` characterization, the density-measure event
identity, and the literal R4 bound.

## Focused replay

```sh
lake env lean \
  Research/NoiseSelectedRectification/R4ConventionalSetwiseTVBridge20260924.lean
```

Result: passed.

All printed theorem dependencies are limited to:

```text
propext
Classical.choice
Quot.sound
```

No `sorryAx` appears.  The final theorem is
`r4_conventional_setwiseTV_le_selected_theta`.

## Integration state

Focused source replay passed. Registration and global replay were performed
after the delegated proof pass; their final evidence appears below.

## 05 integration replay

Registered target builds and the full trusted-boundary replay passed. The
consolidated replay checked 15,128 `VPSP` declarations; coverage was 565 cited
/ 1,261 closure sources / 0 missing / 0 uncovered, and `git diff --check`
passed.
