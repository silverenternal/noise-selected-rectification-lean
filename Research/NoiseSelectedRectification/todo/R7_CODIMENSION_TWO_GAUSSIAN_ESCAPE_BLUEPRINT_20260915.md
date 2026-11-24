# R7 codimension-two Gaussian escape blueprint (2026-09-15)

Status: **candidate closed analytically below; awaiting an independent audit.**
This is a finite exact-model route, not a novelty, priority, general
noncompact-fibre, Q2, or submission claim.

## Candidate and reason for admission

Let `X,Y_1,Y_2` be independent standard normal variables.  For each sign
`s in {+,-}`, let `b_s:[0,infinity)->[c0,c1]` be Borel with
`0<c0<=c1<infinity`, and write `s(x)=+` for `x>=0` and `-` otherwise.  Set

```text
F_b(x,y_1,y_2) = exp(-x^2/4) b_s(|x|) (y_1,y_2),
L = log(1/epsilon),
```

and weight the three-dimensional Gaussian law by
`exp(-|F_b|^2/(2 epsilon^2))`.  Its zero fibre is the noncompact line
`R x {(0,0)}`.  The normal coefficient is positive at every finite point
and tends to zero along that line.  It is structurally different from the
active R7 family: it has two normal Gaussian coordinates and a vector
residual, with decay `exp(-x^2/4)`, whereas active R7 has one normal
coordinate and scalar coefficient `exp(-x^2/2)(1+x^2)^alpha`.

The dimension-two normal integral predicts an `epsilon^2 sqrt(log(1/epsilon))`
normalizer, rather than R7's `epsilon` times its log-tail scale.  Thus the
candidate supplies a concrete test of whether the cutoff-scale mechanism is
dimensionally robust rather than a cosmetic reparametrization of R7.

## Finite proof plan

1. Perform the two-dimensional Gaussian normal integral exactly.
2. Put `T_L=2 sqrt(L)` and establish the inner and outer cutoff errors.
3. Match the result to the power-`p=1` form of the cutoff-scale argument;
   record explicitly why it is not literally the existing square-root
   (`p=2`) proposition.
4. Derive the two-branch sign-ratio conclusion and a constant-coefficient
   numerical regression.
5. Falsify the tempting one-normal-coordinate analogue, and compare the
   exact feature list against current R7 and readable comparator records.

## Falsification gates

* **Wrong normal dimension.** With one normal coordinate and coefficient
  `exp(-x^2/4)`, the below-cutoff factor is proportional to
  `epsilon exp(-x^2/4)`, which is integrable.  It has an ordinary tight
  `O(epsilon)` normalizer, not an escape scale.  The cancellation condition
  for `d` normal coordinates is `d gamma=1/2` when the coefficient is
  `exp(-gamma x^2)`; the candidate has exactly `d=2,gamma=1/4`.
* **Wrong interface identification.** The exact branch kernel is
  `(b_s^2+exp(S_L))^(-1)`, not
  `(a_s^2+exp(S_L))^(-1/2)`.  Calling it an instance of the current
  `p=2` proposition would be false.  It needs the elementary power-kernel
  extension recorded in the evidence.
* **No branch floor.** If `b_s` can approach zero, the uniform inner
  replacement and denominator floor used for the sign ratio fail.  This
  blueprint retains the displayed two-sided bounds.

No manuscript edit is licensed until an independent mathematical audit has
checked the exact reduction, both cutoff errors, and ratio algebra.
