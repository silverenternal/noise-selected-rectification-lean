# R2 finite-tail critical TV repair

Status: **passed finite-tail critical TV proof atom; independently audited.**
This note repairs the critical total-variation assertion in
`R2_NONCOMPACT_PHASE_ROBUST_EXTENSION_20260914.md` under its stated
finite-tail hypothesis (H). Its audit is
`R2_FINITE_TAIL_CRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md`. It does not
establish priority or make an NSR-S claim.

## Setting and statement

Let `epsilon=exp(-L)`, let

```text
q(x) -> q_+ as x -> +infinity,       q(x) -> q_- as x -> -infinity,
S = exp(-q_-)+exp(-q_+),
```

and take the critical coefficient

```text
a(x) = exp(-x^2/2+q(x)),
h_L(x) = [1+exp(2L-x^2+2q(x))]^(-1/2).
```

For the tilted `X` marginal, its Lebesgue density is

```text
p_L(x) = phi(x) h_L(x) / Z_L,
Z_L = integral_R phi(x) h_L(x) dx.
```

Then the law of `Zeta_L=X/sqrt(2L)` converges in total variation to the
probability density

```text
p(z) = exp(-q_-)/S on (-1,0),
       exp(-q_+)/S on (0,1),
       0 otherwise.                                                     (A)
```

Here and below TV is one half of the density `L1` distance.

## Boundedness consequence of (H)

There is an `M<infinity` such that `|q(x)|<=M` for every `x`.  Indeed, the
two tail limits bound `q` outside a compact interval and local boundedness
does so on that compact interval.  This elementary consequence is what makes
the transition strips below uniform; no regularity of `q` is used.

## Exact scaled density

The change `x=sqrt(2L)z` gives the **exact normalized density**

```text
r_L(z) = sqrt(2L) phi(sqrt(2L)z)
         [1+exp(2L-2L z^2+2q(sqrt(2L)z))]^(-1/2) / Z_L.               (B)
```

Equivalently, set

```text
s_L(z) = 1/sqrt(pi) /
  sqrt(exp(-2L(1-z^2)) + exp(2q(sqrt(2L)z))).                         (C)
```

Straight algebra in (B) yields

```text
r_L(z) = (epsilon sqrt(L)/Z_L) s_L(z),
Z_L/(epsilon sqrt(L)) = integral_R s_L(z) dz.                         (D)
```

Thus (C), rather than an informal ``identical argument'', exposes both the
normalizer and the density required for Scheffe's lemma.

## Compact, transition, and outer mass bounds

For every `eta in (0,1/2)`, split the `z` line into

```text
C_eta = {|z|<eta},
K_eta = {eta<=|z|<=1-eta},
T_eta = {1-eta<|z|<=1+eta},
O_eta = {|z|>1+eta}.
```

The global bound on `q` and (C) give `s_L(z)<=exp(M)/sqrt(pi)` everywhere.
Consequently

```text
integral_(C_eta) s_L <= 2 eta exp(M)/sqrt(pi),
integral_(T_eta) s_L <= 4 eta exp(M)/sqrt(pi).                        (E)
```

On the compact bulk pieces of `K_eta`, tail convergence is uniform: for
large `L`, `q(sqrt(2L)z)` is uniformly close to `q_+` on
`[eta,1-eta]`, and uniformly close to `q_-` on `[-1+eta,-eta]`.
Since `1-z^2>=2eta-eta^2`, (C) converges uniformly there to respectively
`exp(-q_+)/sqrt(pi)` and `exp(-q_-)/sqrt(pi)`.  Hence

```text
integral_(K_eta) s_L -> (1-2 eta) S/sqrt(pi).                         (F)
```

Finally, on `O_eta`, the first summand in the denominator of (C) yields

```text
s_L(z) <= exp(-L(z^2-1))/sqrt(pi).
```

Writing `z=1+u` on either tail and using
`z^2-1>=2u` proves

```text
integral_(O_eta) s_L <= exp(-2L eta)/(sqrt(pi)L).                     (G)
```

Equations (E)--(G), followed first by `L -> infinity` and then by
`eta -> 0`, prove the evidence normalizer with no unaccounted boundary mass:

```text
Z_L/(epsilon sqrt(L)) -> S/sqrt(pi).                                  (H)
```

This supplies explicit compact (`K_eta`), central (`C_eta`), transition
(`T_eta`), and outer (`O_eta`) controls requested by Review-1.

## Almost-everywhere density limit and Scheffe conclusion

Fix `z` outside `{-1,0,1}`.  If `0<z<1`, then
`q(sqrt(2L)z)->q_+` and (C) gives

```text
s_L(z) -> exp(-q_+)/sqrt(pi).
```

If `-1<z<0`, the same calculation gives `exp(-q_-)/sqrt(pi)`.  If
`|z|>1`, the first denominator term in (C) tends to infinity, so
`s_L(z)->0`.  Combining these limits with (D) and (H) proves

```text
r_L(z) -> p(z)                                                        (I)
```

for Lebesgue-almost every `z`, where `p` is (A).  Each `r_L` is a probability
density by the exact change of variables in (B); `p` is one as well because
its two interval masses sum to
`[exp(-q_-)+exp(-q_+)]/S=1`.  Scheffe's lemma applied to (I) therefore gives

```text
integral_R |r_L-p| dz -> 0,
TV(Law(Zeta_L), p(z) dz) -> 0.
```

This proves the finite-tail critical TV statement claimed in the robust
extension, under precisely (H) and local boundedness.

## Scope and audit boundary

The proof is confined to the exactly integrated scalar Gaussian product
model.  It proves neither the finite-tail supercritical TV claim nor any
log-tail statement; those require their own displayed normalized-density
arguments.  It is not an originality, priority, or publication conclusion.
