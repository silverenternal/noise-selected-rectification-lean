# G2-2 affine canonical nonescape: selected-source boundary

## Claim under audit

For the literal affine sheet, produce
`HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton ...` from the existing
geometry, without exchanging `forall q, exists n` with `exists n, forall q`.

## Lean-facing dependency chain

1. `affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid` reduces the
   claim to one reciprocal-grid index `n` valid at every literal sheet point.
2. Unfolding `IsReciprocalGridCanonicalOwnedCOVCell`, every such certificate
   contains the field
   `ball q (1 / (n + 1)) subset selectedSource q`.
3. The public strict-IFT constructor exposes only that each selected source is
   open and contains its own centre.  Hence it gives
   `forall q, exists r > 0, ball q r subset selectedSource q`.

The new Lean middleware records step 2 for the actual affine API.  A concrete
shrinking-ball selector proves that the contract in step 3 does not imply a
common positive radius, even when every source is literally an open centred
metric ball.

## Intended atomic proof

* Extract the selected-source containment field from each uniform reciprocal
  certificate; no geometric estimates or choice principles are used.
* Define `shrinkingLocalSource x = ball x (1 / (|x| + 1))` on the real line.
* Prove openness and centre membership pointwise.
* Given a proposed common radius `r > 0`, choose a natural `n` with
  `1 / (n + 1) < r / 2`.  The point `n + r / 2` lies in `ball n r` but outside
  `shrinkingLocalSource n`.

## Failure / retirement gate

This obstruction is retired by either:

* a theorem about Mathlib's actual `Classical.choose`d strict-IFT source that
  supplies one common positive affine-sheet radius, or
* a change of the canonical consumer so that an explicit global affine chart
  can supply the canonical physical region without the selected source.

The explicit global affine chart, constant derivative, and pointwise source
balls do not meet either gate by themselves.

## Semantic audit

The affine residual and the displayed global coordinate remove every
nonlinearity from the geometric calculation, but they do not alter the
definition of `IsCanonicalOwnedCOVCell`.  That definition still requires its
literal metric ball to lie in
`rankSelectedOrthogonalProductChart ... q).source`.

`HasStrictFDerivAt.toOpenPartialHomeomorph` defines this source as
`Classical.choose hf.approximates_deriv_on_open_nhds`.  In the affine case the
approximation inequality is valid on every set, so openness and centre
membership place no quantitative lower bound on the chosen set.  Consequently
the explicit affine equivalence cannot prove a common selected-source ball
through the current public API.  The Lean theorem
`uniform_reciprocalGridCertificate_implies_uniform_selectedSource_ball`
shows that such a common ball is a necessary consequence of the desired
producer, while `shrinkingLocalSource_has_no_uniform_centered_ball` shows it
does not follow from the available pointwise contract.

No claim is made that Mathlib's particular opaque choice actually shrinks;
the result is an interface-level non-derivability statement.  Closing the
producer requires a new theorem about that particular choice or a canonical
consumer based on the explicit affine chart.

## Evidence

Implementation:
`G2_2AffineSheetSelectedSourceUniformityObstruction20260924.lean`.

Focused checks from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetSelectedSourceUniformityObstruction20260924.lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924.lean
```

Both commands finish successfully.  The implementation contains explicit
`#print axioms` commands.  The actual-API extraction and metric countermodel
report only Mathlib's standard `propext`, `Classical.choice`, and `Quot.sound`;
there are no project axioms or free hypotheses in the obstruction theorems.
