# R7 diagonal normal/square exhaustion — evidence (2026-09-23)

## Scope

`R7DiagonalDoubleExhaustion20260923.lean` defines the concrete diagonal raw
target restriction

```text
r7DiagonalTargetMeasure(L,beta,n)
 = r7TargetJointMeasure(L,beta,[-n,n])
     | r7TargetSquareAnnulusNat(n)
```

and maps it by the established tagged square/sign coordinate.  Both cutoffs
use the same natural index `n`.

## Checked statements

Focused compilation succeeded:

```sh
lake env lean Research/NoiseSelectedRectification/R7DiagonalDoubleExhaustion20260923.lean
```

The module proves:

* `tendsto_r7DiagonalTaggedMeasure_apply`: for every Borel tagged event, the
  diagonal tagged measures converge to `r7FullTaggedTargetMeasure`, the
  explicit pushforward of the literal target density with normal window
  `Set.univ`.
* `tendsto_r7DiagonalTaggedMeasure_mass`: the corresponding total masses
  converge to that concrete full tagged raw mass.
* `r7FullTaggedTargetMeasure_univ`: that full tagged raw mass equals
  `(scalarPhysicalRawMeasure L beta) Set.univ`.
* `tendsto_r7DiagonalTaggedMeasure_mass_to_physicalRaw`: the diagonal masses
  consequently converge to the physical raw mass.

The proof first identifies each normal target window as a literal restriction
of the unwindowed target density.  The diagonal sets are monotone and their
union is the complement of the `x = 0` fibre.  That fibre has zero mass under
the full product density, so `tendsto_measure_iUnion_atTop` yields setwise
convergence after the measurable tagged map.

`#print axioms` for all four public theorems reports only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`; the focused file has no
`sorry` or `sorryAx`.

## Boundary

This is setwise convergence on each fixed Borel tagged event and convergence
of total raw mass.  It does **not** prove total-variation convergence, weak
convergence under changing test functions, normalized tagged-coordinate
convergence, or any posterior coordinate law.
