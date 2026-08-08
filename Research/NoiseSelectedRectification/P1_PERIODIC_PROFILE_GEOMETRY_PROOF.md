# P1 periodic-profile geometry: derived constants and physical tail

This document is the proof-level analytic input for the P1 theorem family.
It starts only with `PeriodicSimpleRootProfile` in
`P1PeriodicCleanFibreClass.lean`: a positive period `P`, a `C^3` periodic
profile `g`, finitely many root representatives `R \subset [0,P)`, the exact
root catalogue, and a uniform nonzero derivative lower bound at roots.  In
particular, **no atlas, summability budget, cell radius, complement mass, or
posterior limit is an assumption** below.

Let

\[
 Z=\{r+nP:r\in R,\ n\in\mathbb Z\},\qquad
 F_g(x,y)=(yg(x),y(y-1)),\qquad E_g=\lvert F_g\rvert^2.
\]

The conclusions are uniform over all members of this named profile class,
although their numerical constants may depend on the particular profile.

> **Derived periodic-geometry theorem.**  There exist constants
> `d,rho,c,eta,delta,e_delta>0`, determined by the profile alone, such that
> (i) distinct `z,z' in Z` satisfy `|z-z'|>=d`; (ii) for every `z in Z` and
> `|u|<=rho`, `|g(z+u)|>=c|u|`; (iii) the literal sheet/isolated allocation
> of Lemma 3 has `E_g>=e_delta` on its complement; and (iv) the Gaussian
> prior masses of the isolated cells have a summable, vanishing physical
> translate tail.  The four lemmas below prove the assertion in that order.

## Lemma 1 — literal translates are separated

If `r,s in R` and
`r+nP=s+mP`, then `r=s` and `n=m`.  Indeed, if `n<m`, integrality gives
`m-n>=1`, whence

\[
 r-s=(m-n)P\ge P,
\]

whereas `0<=r<P` and `0<=s<P` give `r-s<P`, a contradiction.  The case
`m<n` is symmetric; then the equality gives `r=s`.  This exact no-collision
fact is formalized in `P1PeriodicProfileGeometry.lean`.

For a positive **uniform** distance, form the finite set of nonzero local
differences

\[
 \mathcal D=\{\lvert r-s+kP\rvert:
 r,s\in R,\ k\in\{-1,0,1\},\ (r,s,k)\ne(r,r,0)\}.
\]

It is nonempty: fixing any `r in R`, the choices `k=1` and `k=-1` occur.
Lemma 1 makes every member positive.  Hence its finite minimum `d_0` is
positive.  Put `d=min(P,d_0)>0`.  For two distinct points of `Z`, write the
difference as `r-s+(n-m)P`.  If `|n-m|>=2`, then

\[
 |r-s+(n-m)P|\ge (|n-m|-1)P\ge P.
\]

If `|n-m|<=1`, the difference is represented in `mathcal D`.  Thus

\[
 z,z'\in Z,\ z\ne z' \quad\Longrightarrow\quad |z-z'|\ge d. \tag{G.1}
\]

This is genuine root separation derived from a finite period pattern.  It is
not the incorrect claim that the finite `Finset` itself contains all roots.

## Lemma 2 — uniform simple-root coercivity

Let `gamma>0` satisfy `gamma<=|g'(z)|` for `z in Z`, as supplied by the
profile.  `C^3` implies that `g'` is continuous.  Periodicity of `g` implies
periodicity of `g'`; `P1PeriodicCleanFibreClass.lean` proves the one-period
identity, and integer iteration gives it for every translate.  For each
representative `r`, continuity of `g'` at `r` supplies `rho_r>0` such that

\[
 |u|\le\rho_r\implies |g'(r+u)-g'(r)|<\gamma/2.
\]

The finite minimum `rho=min_{r in R} rho_r` is positive.  Translating the
estimate and using the reverse triangle inequality gives

\[
 |g'(z+u)|\ge\gamma/2\qquad(z\in Z,\ |u|\le\rho). \tag{G.2}
\]

On the interval joining `z` to `z+u`, the same inequality holds.  Since
`g(z)=0`, the one-variable mean-value theorem yields

\[
 |g(z+u)|=|g'(\xi)u|\ge c|u|,
 \qquad c=\gamma/2,\quad |u|\le\rho. \tag{G.3}
\]

No hidden monotonicity is used: the derivative can change sign neither in a
root neighbourhood nor across a translate because (G.2) is a lower bound in
absolute value and continuity fixes its sign on that connected interval.

## Lemma 3 — physical cells and the root-free energy gap

Choose once and for all

\[
 0<\delta<\min\{d/3,\rho,1/4\}.
\]

Set

\[
 S_\delta=\mathbb R\times[-\delta,\delta],\qquad
 I_{r,n}=(r+nP-\delta,r+nP+\delta)\times(1-\delta,1+\delta).
\]

Equation (G.1) makes the `I_{r,n}` pairwise disjoint; their vertical
interval is disjoint from `S_delta`.  These are literal subsets of source
space, so each likelihood mass has exactly one owner.

The quotient of `[0,P]` after deleting the circular `delta`-neighbourhoods
of `R` is compact and contains no root.  Continuity and the catalogue give

\[
 \eta:=\min\{|g(x)|:x\text{ belongs to this quotient}\}>0. \tag{G.4}
\]

Periodically reducing an arbitrary `x` to that quotient proves the same
bound whenever `dist(x,Z)>=delta`.  On the literal complement
`C=(S_delta union union_{r,n} I_{r,n})^c`, either

1. `y` is outside both vertical intervals, in which case
   `|y(y-1)|>=delta(1-delta)`; or
2. `y in [1-delta,1+delta]` and `x` is outside every root interval, in which
   case `|y g(x)|>=(1-delta)eta`.

Therefore the *actual* energy has a fixed complement gap

\[
 E_g(x,y)\ge e_\delta,
 \qquad e_\delta=(1-\delta)^2\min\{\delta^2,\eta^2\}>0,
 \quad (x,y)\in C. \tag{G.5}
\]

This is sharper than merely saying that an abstract cemetery was assigned a
positive energy: it identifies the source-space partition and its numerical
gap.

Inside an isolated cell, the Lean-checked energy identity and (G.3) give

\[
 E_g(z+u,1+v)=(1+v)^2\{g(z+u)^2+v^2\}
 \ge(1-\delta)^2(c^2u^2+v^2). \tag{G.6}
\]

## Lemma 4 — Gaussian-weighted translated-root tail

Let `w_{r,n}=exp(-(r+nP)^2/4)`.  The exponent `1/4`, rather than `1/2`, is
intentional: a physical cell uses `x=r+nP+u` with `|u|<delta`.  The inequality

\[
 (r+nP+u)^2\ge \tfrac12(r+nP)^2-u^2
\]

therefore gives
`exp(-(r+nP+u)^2/2) <= exp(delta^2/2) w_{r,n}`.  This is the valid uniform
translation from root-centred weights to cell prior weights.  Put
`q=exp(-P^2/4)`, so `0<q<1`.  For
`r in [0,P)` and `n>=1`,

\[
 w_{r,n}\le q^{n^2}\le q^n.
\]

For `n=-k`, `k>=2`, one has `|r-kP|>=(k-1)P`, and hence

\[
 w_{r,-k}\le q^{(k-1)^2}\le q^{k-1}.
\]

The single `n=-1` term is harmless.  Thus for every integer `N>=2`,

\[
 \sum_{r\in R}\sum_{|n|\ge N} w_{r,n}
 \le |R|\left(\frac{q^N}{1-q}+\frac{q^{N-1}}{1-q}\right)\xrightarrow[N\to\infty]{}0. \tag{G.7}
\]

If the tube prior has bounded vertical factor (as it does on
`|v|<delta`), it only multiplies this bound by a profile-independent finite
constant.  Combining (G.6), the change `u=epsilon U`, `v=epsilon V`, and
the standard two-dimensional Gaussian integral shows that the translated
isolated-cell evidence is uniformly `O(epsilon^2)`, with an outer-tail
coefficient controlled by (G.7).  The sheet has a strictly positive
`Omega(epsilon)` evidence lower bound from any fixed compact tangential
interval.  Hence the normalized total isolated mass is `O(epsilon)`.

## Exact scope and remaining analytic work

The four lemmas above finish the geometry, allocation, and countable-tail
part of P1 without adding a summability hypothesis.  They do **not** yet
assert the bounded-Lipschitz posterior limit.  P2 must still carry out the
normal rescaling on the sheet, prove a uniform integrable domination after
the sheet/isolated/complement decomposition, and normalize by the exact
evidence.  The claimed selected limiting density is then proportional to

\[
 \frac{e^{-s^2/2}}{\sqrt{1+g(s)^2}}\,ds\,\delta_0(dh).
\]

The distinction is material: (G.1)--(G.7) prove that the noncompact
countable allocation is legitimate; they are not a substitute for the
posterior-law proof.
