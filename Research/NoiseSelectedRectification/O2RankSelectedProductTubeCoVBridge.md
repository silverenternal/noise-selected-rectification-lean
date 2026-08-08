# O2 rank-selected product-tube/COV bridge

Status: **trusted local product-coordinate and square-COV bridge; not a
nonlinear normal-bundle or Hausdorff coarea theorem.**  The two Lean modules
named below have no local `axiom`, `sorry`, or `opaque` declarations and are
included in the trusted-boundary import.

## Established local statement

At a possibly rank-deficient point (x) of (F:E\to F_0), write



\[
G_x(z)=P_{\operatorname{range}DF(x)}F(z).
\]

The rank-selected orthogonal IFT chart has target

\[
\operatorname{range}DF(x)\times \ker DG_x(x).
\]

`P1CleanStratumProductTube.lean` takes the already explicit
`LocalCleanFullFibreData`: one neighbourhood (U), one parametrization, and
the two supplied image equalities

\[
U\cap F^{-1}(F(x))=\phi(V)=U\cap G_x^{-1}(G_x(x)).
\]

It then proves that, after a target-neighbourhood shrink of the actual IFT
chart, the inverse chart stays in (U), has the literal chart inverse round
trip, and satisfies

\[
 \chi^{-1}(q)\in F^{-1}(F(x))
 \quad\Longleftrightarrow\quad
 q_1=P_{\operatorname{range}DF(x)}F(x).
\]

This is a genuine local product-tube result: the *original* fibre, rather
than only a projected surrogate, is the zero-residual slice.  At the base
point the module also retains the actual normal derivative and the unchanged
rectangular Gram coefficient

\[
\sqrt{\det((DF(x)|_{(\ker DF(x))^\perp})^*DF(x)|_{(\ker DF(x))^\perp})}.
\]

The hypotheses are intentionally stronger than a pointwise rank condition.
They are not derived from the word “clean”; a later clean-fibre theorem must
provide the two local image equalities (or an equivalent normal form).

## Established COV bridge

`P1RankSelectedProductCoV.lean` composes the actual product chart with an
explicit continuous linear target-to-ambient equivalence.  For every
measurable source subset with an explicitly supplied derivative field it
proves the ordinary square change-of-variables identity with the literal

\[
|\det D(\text{ambientized chart})|.
\]

Undoing the target equivalence recovers the first coordinate exactly as
(P_{\operatorname{range}DF(x)}F(z)).  Consequently the module gives a
local integral identity for every projected-residual profile.  It has a raw
residual specialization only when the caller supplies the pointwise profile
identity

\[
r(F(z))=\widetilde r(P_{\operatorname{range}DF(x)}F(z))
\]

on the same chart set.  This makes the nonlinear factorization obligation
visible rather than silently replacing the likelihood of (F) by that of
the projected residual.

## Exact remaining boundary

These modules do **not** establish any of the following:

1. an intrinsic smooth normal-frame/tubular map 
   \(\Phi(s,v)\) for a general embedded clean stratum;
2. the derivative/Jacobian control of that map away from (v=0), including
   the normal-coordinate π/J conversion;
3. a raw-residual factorization on a full tube for a generic clean fibre;
4. nonlinear Hausdorff coarea/disintegration, measurable countable atlas
   allocation, or cross-stratum incidence bounds.

Thus this work closes a real local interface gap: a future geometric proof
can now export full-fibre image data, a product-tube zero-slice, and an
explicit square COV profile identity into the existing P1 normal-envelope
and countable reassembly modules.  It does not permit the general P1 theorem
to be claimed before the four listed analytic/geometric items are supplied.
