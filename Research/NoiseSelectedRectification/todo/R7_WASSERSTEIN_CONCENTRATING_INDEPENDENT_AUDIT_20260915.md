# Independent audit: R7 concentrating-measure Wasserstein comparator (2026-09-15)

Status: **passed as a bounded primary-text audit.** This independently checks
`R7_WASSERSTEIN_CONCENTRATING_PRIMARY_COMPARATOR_AUDIT_20260915.md` against
the recovered PDF. It makes no exhaustive-search, priority, originality, Q2,
or submission claim. R7 remains `priority_unverified`.

## Bytes and identity

The audited primary file is `/tmp/r7_wasserstein_2207.08551.pdf`. Independent
`sha256sum` gives

```text
57f9b9dfe8cb1d62644c4257d80ead549237aa2174496ebbf6d364bf68b2e375
```

and `pdfinfo` reports an unencrypted, 29-page, letter-size PDF. Its title page
identifies *Wasserstein convergence rates of increasingly concentrating
probability measures*, by Mareike Hasenpflug, Daniel Rudolf, and Bjorn
Sprungk, as `arXiv:2207.08551v2 [math.PR] 8 Dec 2023`. This agrees with the
primary comparator's stated preprint identity. The audit did not use the PDF
bytes alone to infer any later journal metadata.

Pages 1--2 and 6--9 were independently rendered and read. Layout-preserving
text extraction was used only to locate the displayed material below.

## Assumption 3.1

The rendered printed p. 6 states that, for `p in N`, the energy
`ell : R^d -> [0,infinity)` satisfies all of (M), (I), (T), (S), and (P).
The three conditions material to the claimed R7 comparison are:

| Source location | Rendered primary-text content | Audit result |
| --- | --- | --- |
| Assumption 3.1(M), p. 6 | The zero set `R_ell` is a finite union of pairwise disjoint manifolds `M_i`, each satisfying Assumption 2.2. That preceding assumption requires `M_i` to be compact, connected, differentiable, orientable Riemannian, with the stated smooth normal-frame structure. | The primary record accurately calls this a finite union of compact minimum manifolds. |
| Assumption 3.1(T), p. 6; Remark 3.3, p. 7 | For one `epsilon>0`, the tubular neighborhoods are pairwise disjoint and, for every `delta in (0,epsilon]`, `inf {ell(x) : x` lies outside their union`}>0`. The remark says (M) makes the union compact and explains that (T) excludes exterior local minima tending to the global minimum. | The primary record accurately identifies a fixed tube-complement positive-energy condition. |
| Assumption 3.1(P), p. 6 | In the normal coordinates `S_i`, the Hessian in the normal variable `t` of `ell o S_i` at `(0,u)` is positive definite for every `u in M_i`. | This is a pointwise positive-definiteness requirement. It is not, by itself, a stated uniform lower-bound condition. |

Thus the primary record's compactness and tube-tail comparison is supported.
One precision matters for the scalar R7 member: its normal Hessian is positive
at each finite point of the zero line, so it satisfies the *pointwise* content
of (P) in its natural normal coordinate. Its failure of Assumption 3.1 comes
already from (M) and (T), not from asserting that (P) is literally false.

## Theorems 3.6 and 3.8

| Source location | Rendered conclusion | Audit result |
| --- | --- | --- |
| Theorem 3.6, pp. 7--8 | For the normalized laws `mu_n` specified by its display (4), under all of Assumption 3.1, the source defines a probability measure `mu` on the union `R'` of the maximal-dimensional minimum manifolds. It states that some finite `K` satisfies `W^p(mu_n,mu) <= K n^(-1/(2p))` for every `n in N`. | The primary record accurately identifies the rate and the fixed limiting law supported on compact minimum components. |
| Theorem 3.8, p. 8 | It retains Assumption 3.1, additionally requires all `M_i` to have the same dimension, and assumes (CB), the displayed nonnegative difference between `phi` and the normalized tubular-slice density. It concludes `W^p(mu_n,mu) <= K n^(-1/2)` for every `n in N`. | The primary record accurately calls this an additional convergence-from-below hypothesis and accurately states the rate. |

The source notes in Remark 3.7 that total variation enters an intermediate
estimate for an auxiliary projected measure. The stated conclusions of
Theorems 3.6 and 3.8 are Wasserstein bounds, not a total-variation limit for
an unbounded transformed coordinate.

## Literal non-instantiation by the R7 scalar family

For the scalar R7 family in the manuscript, set `n=epsilon^(-2)` and write
the energy as

```text
ell_alpha(x,y) = (1/2) exp(-x^2) (1+x^2)^(2 alpha) y^2.
```

Its zero set is exactly `R x {0}`. It cannot satisfy (M), since a finite union
of the source's compact manifolds is compact whereas `R x {0}` is not.
Moreover, for any fixed tubular radius `delta>0`, the points `(x,delta)` lie
outside the radius-`delta` tube of that zero line (up to the immaterial open or
closed boundary convention) and

```text
ell_alpha(x,delta)
 = (delta^2/2) exp(-x^2) (1+x^2)^(2 alpha) -> 0
```

as `abs(x) -> infinity`. Hence the strictly positive infimum demanded by (T)
fails for every fixed tube radius. At finite `x`, the normal Hessian is
`exp(-x^2)(1+x^2)^(2 alpha)>0`, which confirms the pointwise (P) clarification
above while also showing that its infimum along the noncompact zero line is
zero.

Consequently neither Theorem 3.6 nor Theorem 3.8 is instantiated by this R7
family. Their conclusions concern Wasserstein convergence to a fixed
compact-minimum-supported law; the R7 manuscript instead proves explicit
normalizer/sign asymptotics and, in displayed subfamilies, total-variation
laws for escape and residual coordinates. This is a theorem-scope
non-instantiation only. It does not rule out a different theorem in this
paper or elsewhere that treats noncompact, tail-degenerate minimum fibres.
