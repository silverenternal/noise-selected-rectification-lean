# G2 periodic uniform F-local radius: equivariance blocker

## Attempted target

Upgrade the pointwise F-local closed-ball containment at isolated roots to a
single radius valid for all integer roots.

## Verified periodic data

`periodicMixedForward_isolated_normal_form` gives the translation normal
form at root `n`; the output's first coordinate carries `(-1)^n`.  In the
Euclidean NSR-S model,
`periodicPlaneForward_fderiv_toMatrix_at_isolatedPoint` gives

```text
diag(pi * (-1)^n, 1).
```

The P1 translation coordinate has derivative identity.  Thus an equality
between the P1 translation chart and the F-derived rank-selected coordinate
cannot even be type-correct without first inserting an `n`-dependent normal
scale/sign linear equivalence.

## Precise missing interface

The F-local inverse is definitionally
`HasStrictFDerivAt.localInverse` for the root-dependent Euclidean
rank-selected coordinate and root-dependent derivative equivalence.  The
formal library and project have no theorem saying these local inverses are
conjugate under integer source translation plus the required output sign and
normal scale.  There is also no uniform quantitative inverse theorem applied
to that conjugacy.

The next valid atom is therefore not a radius claim: construct explicit
dependent source/target linear equivalences and prove a local-germ
equivariance theorem for the rank-selected coordinate; only then transport a
base-root radius.  No new hypothesis may stand in for this theorem.
