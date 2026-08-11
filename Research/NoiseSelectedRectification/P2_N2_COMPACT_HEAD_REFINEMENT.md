# N2 compact-head refinement from the intrinsic \(G_q\) budget

## The issue this closes

The promoted near-level allocation is countable and Borel after
disjointification.  Its individual cells are not open.  Therefore it is
invalid to argue that a compact subset of the zero fibre has a finite subcover
by *allocated cells*.  A Borel partition can have infinitely many pieces on a
compact set.

The correct finite-head argument must use the pre-existing canonical **open
sources** before disjointification, and only then refine numerator and
denominator with the same finite head plus the same old countable tail.

## Checked topological atom

`P2NSRSNearLevelPhysicalAllocation` now proves

```text
exists_finset_canonicalSourceOfIndex_cover_compact_zeroFibre
```

For every compact \(K\subset F^{-1}(F_*)\), it returns a finite set of
already-derived canonical source indices \(H\) such that

\[
 K\subset U_H:=\bigcup_{i\in H}\operatorname{canonicalSource}(i).
\]

Each source is open, and the proof is exactly finite-subcover compactness;
it does not add an atlas field or a new cover assumption.  The named
`canonicalSourceHeadRegion` retains \(U_H\) as an open physical region.

## Correct N2 assembly order

Let

\[
 \nu_\alpha(A)=\int_{A\cap S_\alpha}G_q\,d\mathcal H^{d_\alpha}
\]

be the literal measure induced by the one intrinsic budget.  The budget first
chooses a finite stratum head with small mass outside it.  Since each
\(\nu_\alpha\) in that head is a finite Euclidean Radon measure, **inner
regularity on the original measurable stratum** (not ambient tightness)
chooses compact \(K_\alpha\subset S_\alpha\) so the finite-head remainder
has arbitrarily small total \(\nu_\alpha\)-mass.  Put
\(K=\bigcup K_\alpha\), apply the checked atom above, and obtain one finite
open source head \(U_H\supset K\).

This distinction is material.  Tightness alone produces an ambient compact
set whose intersection with a merely Borel stratum need not be compact.  The
Lean lemma
`exists_compact_subset_stratum_closedGridIntrinsicGqMeasure_sdiff_lt`
therefore uses the finite Radon inner-regular theorem directly and returns
the subset certificate required to infer \(K\subset F^{-1}(F_*)\).
For a prescribed finite stratum head, the Lean theorem
`exists_finite_stratum_cores_and_common_canonical_source_head` carries out
the finite union of the corresponding source heads and proves coverage by the
one resulting open head.

The new composition theorem
`exists_budget_selected_finite_stratum_cores_and_source_head` makes the
selection order executable rather than merely narrative: it first obtains a
finite literal head whose **countable complement** has small mass under the
single budget, and only then constructs the compact cores and their finite
canonical source head.  It retains the countable-complement and within-head
core tails as distinct quantities until the same nonlinear area estimate
controls both; merging them before that estimate would hide an unjustified
tail constant.

The actual common physical partition is then the **derived refinement**

\[
 (U_H\cap\mathcal N)\quad\dot\cup\quad
 (\mathcal N\setminus U_H)\quad\dot\cup\quad \mathcal N^c,
\]

where \(\mathcal N\) is the pre-existing promoted near-level region.  The
finite first term may be disjointified using only the finite family \(H\);
the second term retains the original physical tail.  This is one refinement
used identically for evidence and every bounded-Lipschitz numerator, not a
separate numerator cover.

`P2NSRSFiniteSourceHeadRefinement.lean` now kernel-checks this exact
two-piece identity before any asymptotic estimate: both pieces are Borel,
disjoint, have union \(\mathcal N\), and

\[
 \int_{\mathcal N} f
 =\int_{\mathcal N\cap U_H}f+
   \int_{\mathcal N\setminus(\mathcal N\cap U_H)}f
\]

for every integrable scalar or Banach-valued integrand.  Thus the later
coarea estimate has exactly one location at which to act; it cannot change
the finite-noise allocation while passing from evidence to an observable.

On the finite head, the existing finite-head normal-Gram radius theorem is
applied to those same source bases.  On the tail, the N1 local rescaling bound
must charge each physical slice to the literal \(\nu_\alpha\) mass; the
finite stratum tail plus compact remainder is then the only tail estimate.

## Remaining analytic edge

This atom deliberately does not claim the last charge inequality.  It needs
the N1/A4 local normal cancellation formula and the injective area/COV
applications to prove a bound of the form

\[
 \sup_{0<\varepsilon<\varepsilon_0}
 \varepsilon^{-q}
 I_{\varepsilon,\mathrm{tail}}
 \le C\sum_\alpha\nu_\alpha(S_\alpha\setminus K_\alpha).
\]

No extra `Summable` sequence is permitted.  Once that inequality is derived,
the same refinement gives both the constant-one evidence tail and the bounded
test tail.
