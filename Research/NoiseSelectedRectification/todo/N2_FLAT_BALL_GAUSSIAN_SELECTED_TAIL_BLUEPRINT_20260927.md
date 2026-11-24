# Complete flat ball-source Gaussian selected-tail theorem

The flat ball-source subclass has an original least-index physical
allocation `S_n` from arbitrary positive-radius balls centered on the
zero line of `F(a,t)=a`. The proved one-time charge in
`N2FlatBallOneTimeIncidenceCharge20260927` says that, if the raw balls cover
the entire zero line, then for every `η>0` an initial head `N` and a
positive `δ` make the standard product Gaussian prior mass of the explicit
incidence tube `I_N(t)` at most `η*t` for all `0<t<δ/2`.

The new theorem has **no added matching-scale localization or charge
hypothesis**. It assumes only zero-line coverage by the stated physical
ball sources. The already proved flat zero projection puts every
`S_{≥N}∩{|a|≤t}` inside `I_N(t)`; monotonicity gives a rank-one sublevel
bound on the same selected tail. Applying the restricted Gaussian shell
theorem yields

```
∀ η>0, ∃ N, ∀ᶠ epsilon→0+,
  epsilon⁻¹ ∫_{S_{≥N}} exp(-a²/(2 epsilon²))
    d(gaussianReal(0,1) ⊗ gaussianReal(0,1)) < η.
```

The shell's exterior exponential term must be divided by `epsilon` and
shown to vanish; a local sublevel bound alone is not the conclusion. The
full claim remains confined to this explicit product-ball subclass. An
independent noncompact witness can be obtained by enumerating integer
centers and using fixed radius two; the Lean-facing witness task is to
prove its raw balls cover every zero-line point, while the resulting zero
fibre `ℝ` is unbounded.

Failure gate: neither this theorem nor its witness identifies the opaque
`NSRSFibreSkeleton` canonical affine source enumeration with these product
metric balls. The generic nonlinear owner `G_q` bridge remains open.

`N2FlatBallGaussianSelectedTail20260927.lean` proves the displayed
Gaussian-normalized selected-tail theorem with only raw zero-line source
coverage. `N2IntegerCenteredFlatBallWitness20260927.lean` instantiates it
with integer centers enumerated by `Equiv.intEquivNat.symm` and radius two;
it proves coverage of the full zero line using `Int.floor` and proves that
the literal zero fibre is unbounded. Thus this is an independent,
noncompact, countable **flat product-ball** witness, not merely an abstract
conditional caller.

Focused replay from the repository root, after building the earlier new
dependencies:

```
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/N2FlatBallGaussianSelectedTail20260927.olean Research/NoiseSelectedRectification/N2FlatBallGaussianSelectedTail20260927.lean
lake env lean Research/NoiseSelectedRectification/N2IntegerCenteredFlatBallWitness20260927.lean
```

Both checks passed. Their printed declarations use only `propext`,
`Classical.choice`, and `Quot.sound`; none has `sorryAx`. Flat product-ball
tail and explicit noncompact witness: passed. Direct equality with the
opaque canonical affine NSR-S selected sources and generic nonlinear N2:
open.
