# G2 periodic isolated local refinement

## Atomic target

For every periodic isolated root, prove that a positive-radius closed ball in
the F-derived Euclidean local-inverse coordinate space has physical image
inside that root's explicit P1 isolated physical box, after the literal
`pairToPlane` transport.

## Method

The local inverse has a strict derivative at its selected coordinate, hence
is continuous there and maps that coordinate back to the base root.  The P1
isolated box is an open neighbourhood of the same root.  Pull it back under
the local inverse, use `Metric.mem_nhds_iff`, and shrink the returned open
ball to a closed ball.

## Scope and limit

This proves an actual local F-to-P1 containment and does not use a new
assumption.  It does not give one fixed radius uniform in the integer root,
does not cover a whole P1 box by one local image, and does not relate the
closed-ball coordinate cell to the product rectangle used by the physical
intrinsic-limit atom.  Those are separate quantitative/refinement duties.

## Acceptance

Direct Lean build, axiom print, focused evidence, and no claim of a global
G2-2 charge transfer.
