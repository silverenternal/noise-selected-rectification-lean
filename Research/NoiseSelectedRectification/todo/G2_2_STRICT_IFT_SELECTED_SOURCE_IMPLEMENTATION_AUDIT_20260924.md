# G2-2 affine strict-IFT selected-source implementation audit (2026-09-24)

## Question

Does the affine sheet's constant derivative let the existing
`rankSelectedOrthogonalProductChart` selected source be identified with a
fixed source, or transported exactly under horizontal translations?

## Actual constructor reduction

This audit follows the implementation rather than only the local-source API.
For a strict derivative witness `hf`, Mathlib 4.32.1 defines
`HasStrictFDerivAt.toOpenPartialHomeomorph` in
`Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean`, lines 115--126,
as

```lean
ApproximatesLinearOn.toOpenPartialHomeomorph f
  (Classical.choose hf.approximates_deriv_on_open_nhds)
  (Classical.choose_spec hf.approximates_deriv_on_open_nhds).2.2
  ...
  (Classical.choose_spec hf.approximates_deriv_on_open_nhds).2.1
```

The downstream constructor in
`Mathlib/Analysis/Calculus/InverseFunctionTheorem/ApproximatesLinearOn.lean`,
lines 392--401, has definitional source exactly its supplied set `s`:

```lean
@[simp] theorem toOpenPartialHomeomorph_source :
  (hf.toOpenPartialHomeomorph f s hc hs).source = s := rfl
```

Therefore the project chain

```text
rankSelectedOrthogonalProductChart
  -> orthogonalSubmersionLocalProductChart
  -> ImplicitFunctionData.toOpenPartialHomeomorph
  -> HasStrictFDerivAt.toOpenPartialHomeomorph
  -> Classical.choose hf.approximates_deriv_on_open_nhds
```

selects the particular choice witness, not an explicit affine global chart.

## Kernel-checked implementation atom

`G2_2StrictIFTSelectedSourceImplementationAudit20260924.lean` proves for the
actual Mathlib constructor:

```lean
(hf.toOpenPartialHomeomorph f).source =
  Classical.choose hf.approximates_deriv_on_open_nhds
```

and proves that the selected set has exactly the witness specification:
contains the base point, is open, and satisfies the required
`ApproximatesLinearOn` estimate.  Both facts are definition-level reductions
or `Classical.choose_spec`; their printed axioms contain only
`propext`, `Classical.choice`, and `Quot.sound`.

## Affine constant-derivative assessment

The affine-sheet facts establish that the residual derivative is constant and
that the displayed rank-coordinate function has the stated translation
behavior.  Those facts can produce an **additional explicit** global
approximation witness for an affine coordinate map.  They do not rewrite the
specific term

```lean
Classical.choose hf.approximates_deriv_on_open_nhds
```

into that witness.  The strict-IFT theorem's existential statement has no
uniqueness/minimality/canonicality clause for its open set.  In particular,
there is no exposed theorem or definitional equation in the current Mathlib
API giving either

```lean
chosenSource q = Set.univ
```

or

```lean
affineSheetHorizontalTranslation a '' chosenSource q =
  chosenSource (translate a q).
```

Thus a source equality or a fixed radius for the **existing selected chart**
cannot presently be derived merely by simplifying the constant derivative.
This is an implementation-level missing interface, stronger and more specific
than the earlier abstract local-source countermodel.  It does not say that the
chosen source is not translation natural, nor that a fixed radius is false.

## Valid routes forward

1. Replace the consumer's selected-source requirement by a supplied explicit
   affine global product chart, and prove its bridge to every current consumer.
2. Prove a new theorem about the literal chosen term above, for example a
   source-transport theorem under the affine re-centering relation.
3. Supply a fixed-radius containment theorem for that literal chosen term.

Only the existing pointwise local-ball theorem is currently justified for the
selected strict-IFT source.

## Replay

```sh
lake build Research.NoiseSelectedRectification.G2_2StrictIFTSelectedSourceImplementationAudit20260924
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused build passed on 2026-09-24 (8,737 jobs).
