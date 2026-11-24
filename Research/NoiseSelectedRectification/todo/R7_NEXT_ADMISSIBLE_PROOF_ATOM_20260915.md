# R7 next admissible proof atom: static anisotropic polynomial phase law (2026-09-15)

Status: **in_progress; blueprint only.** The full three-phase candidate remains
unproved. A smaller admissible matrix-composition predecessor was completed on
2026-09-19 (see `R7_FIXED_MATRIX_DETERMINANT_WEIGHT_COMPOSITION_EVIDENCE_20260919.md`);
this does not discharge the candidate below. This is the next proof candidate
admitted under `15_one_week_q2_submission_delivery_standard_20260915.md`.
It directly joins two current R7 inputs, but is neither a proved result nor a
manuscript integration, source comparison, priority, Q2, or submission claim.

## Predecessor and reason for admission

The active source contains two strictly smaller, already audited exact
families:

* `log_tail_fixed_codimension_polynomial_phase_extension.tex` proves the
  three polynomial phases for the isotropic normal map `y -> y`.
* `log_tail_anisotropic_fixed_codimension_extension.tex` proves a
  constant-coefficient (`beta=0`) escape result for fixed invertible matrix
  normal maps.

The proposed atom is their common finite-dimensional constant-matrix
extension.  It supplies a single exact theorem with both a nontrivial
polynomial phase transition and fixed anisotropic normal geometry.  The
connection to the selected manuscript is therefore explicit, and all
calculation is local to the exact Gaussian family.  No broad literature
screen is a predecessor of the proof atom.

## Exact candidate

Fix an integer `d >= 1`, `beta in R`, and a fixed matrix
`A in GL_d(R)`.  Let `X in R` and `Y in R^d` be independent standard
Gaussians, and define

```text
a_(d,beta)(x) = exp(-x^2/(2d)) (1+x^2)^beta,
F_(d,beta,A)(x,y) = a_(d,beta)(x) A y.
```

Let `P_(d,beta,A,epsilon)` be the normalized law obtained from the standard
Gaussian product law after multiplying by
`exp(-|F_(d,beta,A)(X,Y)|^2/(2 epsilon^2))`.  Write its normalizer as
`Z_(d,beta,A)(epsilon)`, and put

```text
L = log(1/epsilon),
q = d beta,
S_L(t) = t/d - 2L - 2 beta log(1+t),
w_q(t) = t^(-1/2) (1+t)^(-q),
C = A^T A,
D_A(s) = det(I_d + exp(s) C^(-1))^(-1/2).
```

The first required identity is exact:

```text
Z_(d,beta,A)(epsilon)
  = epsilon^d /(sqrt(2 pi) |det A|) K_(A,L),
K_(A,L) = integral_0^infinity w_q(t) D_A(S_L(t)) dt.             (1)
```

The candidate theorem asserts the following, always under
`P_(d,beta,A,epsilon)` as `epsilon -> 0`.

1. If `q > 1/2`, then

   ```text
   Z/(epsilon^d) -> B(1/2,q-1/2)/(sqrt(2 pi) |det A|),
   (X, F/epsilon) ->_TV p_q(x) dx tensor N_d(0,I_d),
   p_q(x) = (1+x^2)^(-q)/B(1/2,q-1/2).
   ```

2. If `q = 1/2`, let `T_L` be the unique positive solution of
   `S_L(T_L)=0` and set `H_L=log(1+T_L)`.  Then

   ```text
   Z/(epsilon^d H_L) -> 1/(sqrt(2 pi) |det A|),
   (sgn X, log(1+X^2)/H_L, F/epsilon)
     ->_TV Unif{-1,+1} tensor Unif(0,1) tensor N_d(0,I_d).
   ```

3. If `q < 1/2`, write `kappa=1/2-q` and let `T_L` be the same root. Then

   ```text
   Z/(epsilon^d T_L^kappa)
     -> 1/(kappa sqrt(2 pi) |det A|),
   (X/sqrt(T_L), F/epsilon)
     ->_TV kappa |z|^(-2q) 1_{|z|<1} dz tensor N_d(0,I_d).
   ```

Thus the static matrix changes the leading evidence by exactly
`|det A|^(-1)` but does not move the threshold `q=1/2`, equivalently
`beta=1/(2d)`.

## Atomic proof DAG

1. **Matrix Gaussian reduction.** Integrate `Y` and factor its determinant:

   ```text
   det(I_d + exp(-S_L(t)) C)^(-1/2)
     = exp(d S_L(t)/2) |det A|^(-1) D_A(S_L(t)).
   ```

   Combine this with the `X` Gaussian density and the two-to-one
   substitution `t=x^2` to establish (1), including every `2 pi` and
   determinant factor.

2. **Matrix soft-cutoff lemma.** Establish, for `s <= 0` and `s >= 0`,

   ```text
   0 <= 1-D_A(s) <= exp(s) tr(C^(-1))/2,
   D_A(s) <= |det A| exp(-d s/2),                                (2)
   ```

   respectively.  These are the only new analytic estimates relative to the
   already proved scalar polynomial theorem.

3. **Unchanged root atom.** Reuse the scalar calculation for `q <= 1/2`:

   ```text
   S_L increasing,  T_L/(2dL) -> 1,
   T_L = 2dL + log(2dL) + o(1) when q=1/2.                       (3)
   ```

   This has no matrix dependence.

4. **Normalizer trichotomy.** Apply (2) in the existing three scalar
   cutoff arguments to prove

   ```text
   K_(A,L) -> B(1/2,q-1/2)                 if q>1/2,
   K_(A,L) = H_L + O_(d,beta,A)(1)         if q=1/2,
   K_(A,L) ~ T_L^kappa/kappa               if q<1/2.             (4)
   ```

   In the first line use dominated convergence (`0 < D_A <= 1`); in the
   other two, the inner error and outer tail are controlled by (2).

5. **Exact joint-density atom.** With `W=F_(d,beta,A)(X,Y)/epsilon`, the
   normalized `(x,w)` density must be checked to be

   ```text
   f_(A,L)(x,w) = K_(A,L)^(-1) (1+x^2)^(-q) phi_d(w)
     exp(-exp(S_L(x^2)) |A^(-1)w|^2/2).                          (5)
   ```

   This also checks that the limiting normal coordinate is `N_d(0,I_d)`,
   despite the anisotropic unscaled `Y` coordinate.

6. **Three TV atoms.** Transform (5) using the same critical log coordinate
   and subcritical `x/sqrt(T_L)` coordinate as the isotropic proof.  Prove
   almost-everywhere convergence to the three displayed probability
   densities; apply Scheffe only after (4) and the limiting masses are
   checked.

7. **Independent audit and integration gate.** A second pass must recalculate
   (1), both inequalities in (2), all three constants, and the Jacobian in
   (5).  Only then may a manuscript input, replay, claim ledger, or readiness
   matrix be changed.

## Finite falsification tests

* **Singular-matrix failure.** With `d=2` and `A=diag(1,0)`, the tilt does
  not constrain the second normal coordinate.  The evidence has order
  `epsilon`, not `epsilon^2`, and `F/epsilon` is supported on a line.  Thus
  invertibility is essential and the candidate must not be generalized to
  singular matrices.
* **Moving-coefficient failure.** Replacing fixed `A` by
  `A(x)=(1+x^2)^gamma I_d` changes the effective exponent from `q` to
  `q+d gamma`; consequently the threshold and constants stated above fail.
  This atom therefore does not cover arbitrary Borel matrix fields.
* **Wrong determinant direction.** For `A=c I_d`, direct rescaling gives
  the factor `c^(-d)`, so a proposed leading constant proportional to
  `|det A|` is false.
* **Threshold regression.** At `d=2`, `beta=1/4`, and for example
  `A=diag(1,2)`, the result must be critical.  At `beta=1/2` it must instead
  be integrable (`q=1`), disproving a dimension-independent critical rule.
* **Jacobian regression.** At `A=I_d`, (1) and (5) must reduce exactly to
  the active fixed-codimension polynomial-phase formulas.  At `beta=0`,
  their subcritical normalizer and TV statement must agree with the constant
  anisotropic theorem after specializing its two branches to the same `A`.

## Scope and retirement condition

This is only a fixed finite-dimensional explicit Gaussian family with one
constant invertible matrix.  It does not establish a theorem for matrix
fields, branch-dependent coefficients, varying codimension, arbitrary
noncompact fibres, or NSR-S posteriors.  It does not supply novelty or
priority evidence.

Retire the candidate if the determinant reduction in (1), a bound in (2),
or any target unit-mass calculation fails; narrow it if the proof works only
for a smaller stated matrix class.  If it passes, its disposition is still
only a scoped analytic atom pending independent audit, source integration,
and the existing direct-comparator gate.
