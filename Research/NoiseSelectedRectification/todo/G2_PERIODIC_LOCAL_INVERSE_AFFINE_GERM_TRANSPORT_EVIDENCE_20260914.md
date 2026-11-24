# G2 periodic isolated local-inverse affine germ transport

Status: **completed proof atom**.

`P2NSRSPeriodicIsolatedLocalInverseTransport.lean` proves
`periodicIsolated_euclideanLocalInverse_affine_germ_transport`.  Let `Xi_0`
and `Xi_n` be the strict Euclidean rank-selected local inverses at isolated
roots zero and `n`.  On a neighbourhood of the selected coordinate at root
zero,

```text
sourceTranslation_n (Xi_0(q)) = Xi_n(Q_n(q)),
```

where `sourceTranslation_n` is the literal source affine translation and
`Q_n` is the already checked dependent range/kernel `WithLp` equivalence.

The proof does not coerce the affine source translation into a linear map.
It transports the strict inverse germ through its inverse translation and
uses `HasStrictFDerivAt.localInverse_unique`.  The nonlinear coordinate
conjugacy is supplied by
`P2NSRSPeriodicIsolatedFrozenResidualConjugacy.lean`.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSPeriodicIsolatedLocalInverseTransport.lean
```

The printed axiom boundary for the new theorem is only `propext`,
`Classical.choice`, and `Quot.sound`.

This is a germ equality.  It supplies neither an explicit nor a uniform
coordinate radius, no equality of selected compact COV domains, and no
canonical-allocation/slice-charge comparison.  Those remaining conditions
are still required for the G2-2 bridge.
