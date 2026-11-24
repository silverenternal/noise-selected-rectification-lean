# N3 canonical first-source zero incidence (2026-09-26)

`N3CanonicalFirstSourceZeroIncidence20260926.lean` closes the incidence premise
for one **actual** promoted allocation cell. The arbitrary Lindelöf enumerated
point may lie off the zero fibre, but `nearLevelCanonicalSource` obtains its
source through `chosenCanonicalSourceIndex`. That index contains a literal
stratum point. By `mem_reciprocalGridCanonicalOwnedCOVCellSource`, the point
lies at the centre of the selected positive-radius source ball. This holds in
particular for source index `0`, independent of the opaque enumeration.

There are no predecessor sources at index `0`. The previously proved
`selectedCell_mem_interior_of_avoids_predecessor_closures` therefore puts this
centre inside the literal allocated cell interior. Applying
`exists_first_selectedCell_positive_floor_of_zero_stratum_incidence` gives a
positive eventual lower bound for the actual cell's likelihood integral
divided by `epsilon ^ data.normalRank x`.

This resolves existence of a positive cell at the rank of its actual centre.
The theorem does not assert that this centre has globally minimum normal rank,
so it alone does not provide a full-evidence floor at a separately specified
minimum-rank exponent.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N3CanonicalFirstSourceZeroIncidence20260926.lean
```

Passed. All three printed theorem axiom sets contain only `propext`,
`Classical.choice`, and `Quot.sound`; none contains `sorryAx`.
