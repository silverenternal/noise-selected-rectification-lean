# G2-2 affine canonical nonescape open-envelope obstruction blueprint (2026-09-24)

Status: **passed as an exact interface counterexample**.

## Exact gate

`HasCanonicalNearLevelNonescape` has quantifier order

```lean
exists level > 0, forall x,
  norm (residual x) < level -> x in canonicalPhysicalRegion.
```

For the affine sheet the residual is the vertical coordinate.  The currently
available selected-source interface gives only a positive neighbourhood at
each point of the noncompact horizontal zero fibre.  This blueprint tests
whether openness plus that pointwise neighbourhood property can supply the
uniform residual level.

## Atomic countermodel

On `Real x Real`, use the literal affine residual

```text
R(s,v) = v
```

and the open envelope

```text
U = {(s,v) | |v| * (|s| + 1) < 1}.
```

Prove:

1. `U` is open;
2. the complete zero fibre `{(s,0)}` is contained in `U`;
3. consequently every zero-fibre point has a positive metric ball contained
   in `U`;
4. nevertheless no `level > 0` satisfies
   `{p | |R p| < level} subset U`.

For step 4, at a proposed `level > 0` take

```text
p = (2 / level, level / 2).
```

Then `|R p| = level / 2 < level`, while

```text
|level / 2| * (|2 / level| + 1) = 1 + level / 2 >= 1,
```

so `p` lies outside `U`.

## Semantic boundary

This is an exact affine counterexample to the implication

```text
open envelope + complete zero-fibre coverage + pointwise positive balls
  => uniform near-level nonescape.
```

It is not a counterexample to the proposition that the repository's opaque
`canonicalPhysicalRegion` may happen to satisfy nonescape.  Its purpose is to
show that the currently exported local selected-source facts cannot prove
that proposition without fixed-radius/source-transport middleware or a
separate global argument.

## Pass / retirement gate

Pass after a focused Lean replay and axiom audit of all four atoms above.
Retire the obstruction only after either a literal fixed-radius theorem for
the actual selected source or a direct proof that the actual canonical
physical region contains a uniform affine strip.

The focused replay passed on 2026-09-24.  The theorem package is implemented
in `G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924.lean`.
