# R7 critical asymmetric-tail coefficient blueprint

Status: **conventional-proof atom in progress.**  This file specifies the
exact fixed-family target.  It makes no priority, novelty, or
submission-readiness assertion.

## Target

Let

```text
a(x) = exp(-x^2/2) (1+x^2)^(1/2),
F_c(x,y) = a(x)c(x)y,
```

where `c` is Borel, globally bounded above and away from zero, and has
possibly distinct positive one-sided limits

```text
c(x) -> c_+ as x -> +infinity,
c(x) -> c_- as x -> -infinity.
```

Under the Gaussian-product law tilted by `exp(-F_c^2/(2 epsilon^2))`, use

```text
R_L = log(1 + X^2)/A_L,
W_epsilon = F_c(X,Y)/epsilon,
```

where `T_L-log(1+T_L)=2 log(1/epsilon)` and `A_L=log(1+T_L)`.  The intended
conclusion is

```text
Z^c(epsilon)/(epsilon A_L)
  -> (c_+^(-1) + c_-^(-1))/(2 sqrt(2 pi)),

(sign X, R_L, W_epsilon) ->TV pi tensor Unif(0,1) tensor N(0,1),
pi({s}) = c_s^(-1)/(c_+^(-1)+c_-^(-1)).
```

## Atomic route

| atom | check | disposition |
|---|---|---|
| A1 | Integrate the Gaussian normal coordinate and make the two signed `x^2`, `log(1+x^2)` changes of variables. | direct exact identity |
| A2 | For one fixed positive tail constant `b`, establish the critical integral scale `H_(epsilon,b)=A_L/b+o(A_L)`. | inherited elementary scalar estimate, reproduced in proof record |
| A3 | Apply A2 separately to each signed tail, with a fixed compact head removed, giving the `s`-branch contribution `A_L/(2c_s)+o(A_L)`. | tail squeeze |
| A4 | Divide the exact joint density by the resulting normalizer.  Its a.e. limit is `pi({s}) 1_(0,1)(r) phi(w)`. | direct density limit |
| A5 | Use Scheffe on counting measure times Lebesgue measure. | probability-density verification |

The complete derivation is recorded in
`R7_CRITICAL_ASYMMETRIC_TAILS_20260914.md` and its minimal compilable source
is `manuscript/r2_beta_phase/log_tail_critical_asymmetric_tails_standalone.tex`.

## Boundary

The unequal-tail conclusion is not the common-tail proposition with a
cosmetic change.  When `c_+ != c_-`, the limiting sign law is not uniform.
This atom assumes a fixed Borel coefficient with two positive finite tail
limits.  It does not cover epsilon-dependent coefficients, a zero or
infinite tail coefficient, absent tail limits, general noncompact fibres,
or any claim of priority.
