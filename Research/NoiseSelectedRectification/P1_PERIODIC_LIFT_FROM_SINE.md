# Lifting the completed sine route to a periodic simple-root profile

This is the implementation map for P1/P2.  It prevents a common error: taking
the completed `sin(pi*x)` proof as informal motivation while leaving a hidden
trigonometric estimate or an integer-only enumeration in the general result.

| Completed sine component | Profile-uniform replacement | Required proof, not assumption |
| --- | --- | --- |
| Integer branch `n` | Pair `(r,n)` with `r` in the finite root set and `n` in `Z` | `periodicRootPoint r n = r+nP` is a literal source coordinate. |
| `|sin(pi u)| >= 2|u|` on a fixed interval | `|g(z+u)| >= c|u|` for every translated root | Continuity of `g'`, finite root representatives, derivative periodicity, and the mean-value theorem. |
| Unit-width isolated boxes | Radius `delta < min(d/4,rho,1/4)` | Finite circular root separation and the derived simple-root neighbourhood. |
| Integer Gaussian budget | `exp[-(r+nP)^2/4]` for each `(r,n)` | For `r in [0,P)`, derive a geometric/exponential majorant separately for positive and negative `n`, then sum over the finite `R`. |
| Sine-specific complement estimate | A positive gap on one compact period complement plus quartic growth in `y` | Compactness of the root-free part of `[0,P]` and periodic reduction of the `x` coordinate. |
| Sheet normal coefficient `sqrt(1+sin(pi s)^2)` | `sqrt(1+g(s)^2)` | Exact sheet energy identity and one-dimensional normal rescaling. |

## The only new global estimate

For $r\in[0,P)$, the sequence $r+nP$ satisfies, outside a fixed finite set of
integers,
\[
 |r+nP|\geq \tfrac P2 |n|.
\]
Hence
\[
 e^{-(r+nP)^2/4}\leq e^{-P^2n^2/16}
 \leq e^{-P^2|n|/16}\quad(|n|\geq1),
\]
after enlarging the finite head if needed.  Both half-series are geometric;
summing over finite $R$ yields the physical countable-cell budget.  This is
the exact profile-level replacement for the concrete
`periodicIsolatedGaussianBudget` proof in
`P1PeriodicMixedCodimensionGaussianTail.lean`.

## Scale ledger

The manuscript uses the unnormalised likelihood
`exp(-|F_g|^2/(2 epsilon^2))`.  The sheet has one normal integration and is
therefore order $\epsilon$; every isolated cell has two normal integrations
and is order $\epsilon^2$.  Thus the countable isolated evidence is
$O(\epsilon^2)$ against a strictly positive order-$\epsilon$ sheet evidence
floor, and its normalized mass is $O(\epsilon)$.  A normalized Gaussian
likelihood shifts both displayed evidence powers by the same global factor and
does not change the posterior statement.

## What cannot be copied mechanically

The sine code has exact trigonometric residual identities and an integer
enumeration.  The general proof must not import either as an unstated lemma.
Only the following parts are reusable unchanged: literal change of variables,
normal Gaussian integration, the numerator/denominator normalization order,
and the bounded-Lipschitz reassembly.  Every use of the sine lower bound,
fixed radius, or integer depth must be replaced by the profile-specific
derivation in the table above.
