# R4 fused-boundary quantitative atom: blueprint

Status: `candidate proof atom; no priority claim`.

## Target

For positive integers `m,n`, set `p=m+n` and

```text
h_lambda(y) = exp(-y^(2m) (y-lambda)^(2n) / 2),
H(lambda)   = integral_R h_lambda(y) dy,
Pi_lambda   = h_lambda(y) dy / H(lambda).
```

The target is the quantitative fused-end statement, for `abs(lambda) <= 1`,

```text
abs(H(lambda) - C_p) <= J_(m,n) abs(lambda),
d_TV(Pi_lambda, Pi_0) <= J_(m,n) abs(lambda) / b_(m,n),
```

where

```text
C_p = integral_R exp(-abs(y)^(2p)/2) dy,
b_(m,n) = 2 exp(-2^(2n-1)) > 0,
```

and `J_(m,n)` is one explicit finite integral specified in the evidence
record.  Thus `Pi_lambda -> Pi_0` in total variation as `lambda -> 0`.

Combined with R4 T1/T2, this yields the actual-residual subcritical limit:
if `epsilon -> 0`, `tau / epsilon^(1/p) -> 0`, then the law of
`X / epsilon^(1/p)` converges in total variation to the fused `p`-contact
law.  With a globally Lipschitz prior this has a two-parameter bound of the
form `O(epsilon^(1/p) + abs(tau)/epsilon^(1/p))`.

## Finite proof DAG

1. On the segment between `0` and `lambda`, differentiate `h_t(y)` in `t`.
   For `abs(t) <= 1`, bound `abs(partial_t h_t(y))` by an integrable function
   `q_(m,n)(y)`.
2. Apply the pointwise mean-value theorem and integrate to get
   `norm_1(h_lambda-h_0) <= J_(m,n) abs(lambda)`.
3. Integrate `h_lambda` on `[-1,1]` to obtain the uniform denominator floor
   `H(lambda) >= b_(m,n)`.
4. Use the standard normalization inequality to obtain the TV estimate.
5. Add the compact-window R4 T1/T2 estimates for the actual prior.  Do not
   infer a rate for a merely continuous prior.

## Boundary

This is a scalar, positive, real integral estimate.  It does not prove a
normal-form theorem, compare with prior literature, establish novelty, or
change R4's publication gate.
