# R7 square/sign branch-joint transport evidence — 2026-09-23

Status: **kernel-checked reusable coordinate primitive; the concrete R7 joint-law identity remains open.**

`R7SquareSignJointLawTransport20260923.lean` defines the literal measurable map

```text
(x, y) ↦ ((x², sign(x)), y)
```

and the induced weighted joint law

```text
squareSignJointLaw κ w = map squareSignJointCoordinate (κ.withDensity w).
```

It kernel-checks four facts:

1. `Real.sign` is measurable (by an explicit negative/zero/positive partition);
2. the complete square/sign/auxiliary-coordinate map is measurable;
3. a certified weighted composite pushforward transports the physical `L¹`
   discrepancy to the original weighted coordinates;
4. if the induced branch-joint law is identified with a coordinate law `ν` and
   a measurable physical map sends `ν` to `μ`, then the physical discrepancy
   equals the coordinate discrepancy integrated against `ν`.

Focused replay:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7SquareSignJointLawTransport20260923.lean
```

The replay succeeds and each printed declaration has only the standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Exact remaining concrete obligation

For the literal scalar R7 posterior/candidate pair, no source currently
provides a normalized joint physical law on `(x,y)`, nor proves its image
under this map.  The needed theorem must give a concrete equality of measures
between `squareSignJointLaw κ w` and an explicit law on `(t,s,y)`.  Away from
`t=0`, the square COV density has one contribution
`(1 / 2) * t^(-1/2)` for each `s ∈ {-1,1}` (with the original joint density
composed with `s * sqrt t`); the sum over signs has `t^(-1/2)`.  Any normal
Jacobian/Radon--Nikodym factor and the candidate's head renormalization must
occur in that same equality.

The map retains `sign(0)=0`.  Therefore a two-branch formula additionally
requires a proved zero-fibre mass statement; it cannot silently discard an
atom at `x=0`.  Neither the scalar normalizer identity nor the existing
matrix COV results establishes this measure identity or the absolute-density
formula.  Consequently this atom does **not** prove an R7 posterior TV law or
make `physicalDensityTV` an identified total variation distance.
