# G2 periodic isolated sign conjugacy

## Target

Construct the explicit root-dependent output reflection and prove that the
periodic forward map in the P1 isolated translation coordinate is conjugate
to the root-zero germ by that reflection.

## Formula

For `S_n(a,b) = ((-1)^n*a,b)` and the existing source translation
`T_n(u,v) = (n+u,1+v)`, prove

```text
F(T_n(u,v)) = S_n(F(T_0(u,v))).
```

Also prove that `S_n` is an involution.  This is a literal consequence of
the already checked isolated normal form; no inverse-function theorem or
localInverse naturality is assumed.

## Role and limit

The theorem supplies the sign component of a future F-coordinate conjugacy.
The remaining `pi` normal scaling arises when converting the raw forward
residual to the derivative-normalised rank-selected coordinate.  Establishing
that conversion and transporting `HasStrictFDerivAt.localInverse` are later
proof obligations.
