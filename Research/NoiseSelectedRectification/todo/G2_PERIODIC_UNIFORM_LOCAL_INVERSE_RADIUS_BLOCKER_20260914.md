# G2 periodic isolated-root uniform F-local radius: boundary audit

Status: `blocked` for the unconditional uniform-radius claim.

## Established Lean evidence

`P2NSRSPeriodicIsolatedLocalRefinement.exists_isolatedLocalInverse_closedBall_subset_explicitTube`
proves, for each `n`, the pointwise statement

```text
exists r_n > 0,
  Xi_n '' closedBall p_n r_n subset periodicIsolatedTube n.
```

`P2NSRSPeriodicIsolatedLocalInverseTransport.periodicIsolated_euclideanLocalInverse_affine_germ_transport`
proves the root transport only as

```text
forall^eventually q near p_0,
  T_n (Xi_0 q) = Xi_n (Q_n q).
```

The new checked module
`P2NSRSPeriodicIsolatedUniformRadiusBoundary.lean` proves the remaining
physical part:

```text
T_n (periodicIsolatedTube 0) subset periodicIsolatedTube n.
```

It also records a fully proved conditional assembly theorem.  A single root
zero ball transports to every physical tube once one supplies one common
coordinate-ball transport premise.

## Why the unconditional extraction is invalid now

For each fixed `n`, `Metric.mem_nhds_iff` can turn the eventual germ equality
into some positive radius `delta_n`.  The available theorem has the order of
quantifiers `forall n, exists delta_n`; it does not give
`exists delta > 0, forall n`.  Exact periodic formulas for the forward
coordinate do not change this fact because Lean's strict local inverse is
only specified by its germ, and the proof of inverse uniqueness likewise
returns an eventual equality.

There is a second, independent quantitative obligation.  The dependent
coordinate transport `Q_n` is a continuous linear equivalence, but no checked
theorem currently states that it maps `closedBall p_0 r` into the target
closed ball of the same radius.  Such a theorem needs an isometry proof for
the range reflection, the zero-kernel factor, and the `WithLp 2` product
transport, or a uniform operator-norm bound with a corresponding radius loss.

## Exact next proof obligations

1. Prove a periodic-equivariant local-inverse selection statement with a
   root-independent coordinate neighborhood, or establish a quantitative IFT
   radius at root zero and transport every bound through the explicit affine
   conjugacy.
2. Prove `Q_n` is an isometry (or provide a uniform norm bound) on the
   dependent `WithLp 2` coordinate products.
3. Apply
   `uniform_closedBall_containment_of_uniform_coordinate_transport` after
   converting the source ball through that isometry.

No G2 global coefficient, allocation comparison, or uniform radius is claimed
by this artifact.
