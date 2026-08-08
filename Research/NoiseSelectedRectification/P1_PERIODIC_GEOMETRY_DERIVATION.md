# P1 — periodic geometry derived from the profile hypotheses

This note supplies the analytic bridge that the Lean profile interface does
**not** assume: for every `PeriodicSimpleRootProfile`, the countable geometry
used by the posterior proof is a consequence of a finite simple-root pattern
and a Gaussian prior.  The intended manuscript must reproduce these arguments
as lemmas, not cite this note as an assumption.

## Constants obtained from one period

Write `Z={r+nP : r in R, n in Z}`.  Since `R` is finite, distinct modulo the
period, and contained in `[0,P)`, there is a circular separation `d>0` between
distinct elements of `Z`.  The `C3` hypothesis makes `g'` continuous.  The
uniform root condition `|g'(z)|>=gamma` and periodicity therefore give a
single `rho>0` such that

\[
 |g'(z+u)|\ge \gamma/2\quad(z\in Z,\ |u|\le\rho).
\]

The mean-value theorem gives

\[
 |g(z+u)|\ge c|u|,\qquad c=\gamma/2,quad |u|\le\rho .\tag{P1.1}
\]

Choose
`delta < min(rho,d/4,1/4)`.  The closed part of a fundamental period outside
the `delta`-neighbourhoods of `R` is compact and contains no zero of `g`.
Consequently `|g|>=eta>0` there.  This proves, rather than assumes, both the
local simple-root scale and the period-cell residual gap.

## Literal allocation and energy

Use the sheet strip `S=R x (-delta,delta)` and the actual disjoint cells

\[
 I_{r,n}=(r+nP-\delta,r+nP+\delta)\times(1-\delta,1+\delta).
\]

They are pairwise disjoint by the circular separation and disjoint from `S`
because `delta<1/4`.  They are subsets of the physical state space, not labels
whose masses are later added with an overlap convention.

The Lean-checked identities in `P1PeriodicCleanFibreClass.lean` give

\[
 E_g(s,h)=h^2[g(s)^2+(h-1)^2]\ge h^2/4\quad(|h|\le1/2), \tag{P1.2}
\]

and, for `z=r+nP`,

\[
 E_g(z+u,1+v)=(1+v)^2[g(z+u)^2+v^2]
 \ge (1-\delta)^2(c^2u^2+v^2). \tag{P1.3}
\]

The latter uses (P1.1).  On the complement of `S` and all `I_{r,n}`, reduce
the `x` coordinate modulo `P`: the compact period-cell gap `eta`, together
with the quartic growth of `y^2(y-1)^2`, gives a positive `e_delta` such that
`E_g>=e_delta`.  This is the needed literal complement gap.  No `Summable`,
`complementMass`, normal frame, or posterior tail is introduced as a premise.

## Gaussian weighted countable tail

For any root representative `r in [0,P)`, the root-centred series

\[
 \sum_{n\in\mathbb Z} \exp[-(r+nP)^2/2] < \infty,
\]

and its tail tends to zero uniformly over the finite set `R`.  For the
literal cell coordinate `x=r+nP+u`, `|u|<=delta`, use
`x^2 >= (r+nP)^2/2-delta^2`; hence its Gaussian prior is bounded by the
summable weight `exp(delta^2/2) exp(-(r+nP)^2/4)`.  Multiplying by the uniform
local normal envelope from (P1.3) proves the `N -> infinity` tail of the
literal isolated-cell integrals.  The sheet contributes the one
ordinary integral `int exp(-s^2/2) ds`; it needs no chartwise summability.
An unnormalised evidence lower bound of order `epsilon` follows by restricting (P1.2) to
`|s|<=1`, `|h|<=a epsilon`, where the Gaussian prior is bounded below and the
residual energy is bounded above by a fixed multiple of `epsilon^2`.

With the posterior convention used in the manuscript, the likelihood is the
bare exponential rather than a normalized two-dimensional Gaussian kernel.
Consequently the sheet has evidence of order `epsilon`, while (P1.3) makes
each isolated two-normal cell order `epsilon^2`; after the finite-root
Gaussian-weighted sum, their normalized posterior mass is therefore
`O(epsilon)`.  Multiplying the likelihood by its common Gaussian normalizing
constant changes both evidence powers but not the posterior or this relative
selection statement.

## Consequence for the proof

P1 reduces the global theorem to a finite number of uniform one-period
constants.  P2 may therefore apply local normal integration on `S`, sum the
isolated cells only after their Gaussian tail is controlled, and divide only
after the sheet evidence floor is established.  The key noncompactness is
still real—the sheet and the root translates are unbounded—but its control is
derived from periodic geometry, not postulated as a countable atlas budget.
