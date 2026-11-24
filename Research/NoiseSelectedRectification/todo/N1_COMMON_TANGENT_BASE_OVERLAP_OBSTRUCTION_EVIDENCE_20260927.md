# N1 projected-base obstruction: checked evidence (2026-09-27)

Focused command:

```sh
lake env lean Research/NoiseSelectedRectification/N1CommonTangentBaseOverlapObstruction20260927.lean
```

It passes. Both printed theorem axiom closures contain only `propext`,
`Classical.choice`, and `Quot.sound`.

`projected_collision_forbids_disjoint_bases` has no analytic or model
assumptions: for arbitrary cells `C_i,C_j` in a normal × tangent product,
points `p∈C_i`, `q∈C_j`, `i≠j`, and `p.tangent=q.tangent`, there cannot be a
pairwise disjoint family `B_k` containing every `Prod.snd '' C_k`.

`two_disc_common_tangent_bases_impossible` supplies such a collision after
disjointifying two equal-radius open discs centred on a zero fibre. This
formally refutes deriving the *disjoint-base* condition solely from ambient
cell disjointness. It is not a model-specific counterexample to the actual
opaque canonical selected balls. The formalized periodic selected physical
tail uses the original cells but supplies eventual tail control through a
different compact-head argument, not the N1 per-cell summable coefficient.
