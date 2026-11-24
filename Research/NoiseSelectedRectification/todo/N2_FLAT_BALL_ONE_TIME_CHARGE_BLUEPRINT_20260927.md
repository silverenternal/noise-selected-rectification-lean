# Flat ball-source one-time incidence charge: compact-core atom

The flat selected-ball subclass already has exact matching-scale
localization (`N2FlatBallIncidenceLocalization20260927`). Its remaining
condition is the mass of the **single physical union**
`I_N(t)=⋃_{n≥N}(S_n∩thickening(2t,T_n))`.

Assume the original open source balls `U_n=ball((0,c_n),r_n)` cover every
zero-line point `(0,s)`. For every compact tangent core `K`, the existing
open-cover tube lemma gives a finite source head and `δ>0` containing
`ball(0,δ)×K`. Least-index allocation promotes it to an initial selected
head. Consequently, with `N` beyond that head and `0<2t<δ`,

```
I_N(t) ⊆ ball(0,2t) × Kᶜ.
```

This is a physical-coordinate one-time charge: it removes all duplicated
earlier owner labels before measuring anything. The atomic Lean target is
this exact inclusion, using the original ball sources and selected cells.

For product prior `μ_normal.prod ν_tangent`, the measure formula gives
`(μ_normal.prod ν)(I_N(t))≤μ_normal(ball(0,2t))*ν(Kᶜ)`.
The Lean file proves two checked normal-strip bounds: for Lebesgue normal
volume the factor is exactly `4t`; for the standard Gaussian normal prior
it is at most `gaussianPDFReal(0,1,0)*4t`, derived from the Gaussian density
ceiling at zero. Mathlib's tightness theorem for the finite tangent
Gaussian then supplies compact `K` with `ν(Kᶜ)` arbitrarily small. The final
Lean theorem proves, for every `η>0`, a finite initial head `N` and
`δ>0` such that all `0<t` with `2t<δ` satisfy

```
((gaussianReal 0 1).prod (gaussianReal 0 1)).real (I_N(t)) ≤ η*t.
```

This is the uniform finite-head form of a rank-one one-time charge. No
separately assumed `C_N` sequence or per-cell coefficient is used. A later
shell consumer may take `η` arbitrarily small and then take `epsilon↓0`.

Failure gate: without zero-line source coverage, a fixed compact core can
remain in every selected tail. Without a normal strip `O(t)` bound, a prior
with an atom at normal coordinate zero has incidence mass that does not
shrink at rank-one scale. Neither missing fact may be hidden in a per-cell
summable coefficient. The result concerns the flat ball-source subclass,
not the opaque current affine canonical source enumeration until its exact
Euclidean-to-product transport is proved.

`N2FlatBallOneTimeIncidenceCharge20260927.lean` passes:

```
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/N2FlatBallIncidenceLocalization20260927.olean Research/NoiseSelectedRectification/N2FlatBallIncidenceLocalization20260927.lean
lake env lean Research/NoiseSelectedRectification/N2FlatBallOneTimeIncidenceCharge20260927.lean
```

The printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`; none has `sorryAx`. Flat ball-source one-time standard
Gaussian incidence charge: passed. Direct transport of the opaque canonical
affine source enumeration to this exact product-ball subclass: open.
