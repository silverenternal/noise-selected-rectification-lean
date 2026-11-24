# G2 rank-selected local-inverse affine-conjugacy interface

Status: **completed reusable analytic transport atom**.

`P2RankSelectedLocalInverseAffineConjugacy.lean` proves
`rankSelectedLocalInverse_congr_of_affineConjugacy`. It applies to arbitrary
complete real normed source `E` and two arbitrary normed coordinate targets
`A`, `B`. Given strict derivatives of coordinate maps at the related bases,
a continuous-linear source transport `T`, a supplied continuous-linear target
equivalence `Q`, and a germ equality

```
coordinate1 (T z) = Q (coordinate0 z),
```

it proves the exact local-inverse transport identity

```
T (localInverse0 q) = localInverse1 (Q q)
```

eventually at the base coordinate.

The proof derives the candidate local left inverse explicitly and invokes
`HasStrictFDerivAt.localInverse_unique`. Its printed axiom audit contains
only `propext`, `Classical.choice`, and `Quot.sound`; it has no `sorryAx` or
new axiom boundary.

This is an interface result. It does not claim that the periodic isolated
roots already supply the required `Q`, nor does it claim a uniform local
radius.
