# O2 sinusoidal countable-fibre witness

**Status: an explicit analytic validation witness for the O2 hypotheses; not
a replacement for the general clean-fibre theorem.**  The radial construction
remains the project’s hard multibranch example.  This elementary model is
included for a different reason: it makes every part of the literal
`pi / J`, countable-atlas, and escaped-near-level chain visible without
assuming a summable envelope.

## The map and its clean nonproper fibre

Let the prior on `R^2` have density

\[
 p(x,z)=(2\pi)^{-1}\exp(-(x^2+z^2)/2),
\]

observe `y=0`, and set

\[
 F(x,z)=\sin(\pi(x-1/2)).
\]

The zero fibre is the countable disjoint union

\[
 S_n=\{(n+1/2,z):z\in\mathbb R\},\qquad n\in\mathbb Z.
\]

Each `S_n` is a clean codimension-one regular stratum.  In the orthonormal
normal coordinate `v` and tangent coordinate `z`,

\[
 \Phi_n(z,v)=(n+1/2+v,z),\quad
 A_n v=\pi(-1)^n v,\quad
 J_n=\sqrt{\det(A_n^*A_n)}=\pi. \tag{S1}
\]

This is an actual rectangular normal Gram coefficient, not a lower singular
scale substituted for it.  To make the atlas countable with relatively
compact base cells, use

\[
 C_{n,k}=\{(n+1/2,z): k\le z<k+1\},\qquad (n,k)\in\mathbb Z^2,
\]

and fix any bijection `N -> Z x Z`.  Half-open boundaries are
Hausdorff-null; they give a literal disjoint base allocation rather than an
informal overlapping chart sum.

For a fixed `rho`, allocate the physical strips by
\[
 B_{n,k}=\{(n+1/2+v,z): |v|<\rho,\ k\le z<k+1\}.
\]
The strips are pairwise disjoint for distinct `n` because `rho<1/2`, and
their `z`-boundaries are one-dimensional Hausdorff-null in the fibre.  Thus,
away from those boundaries, the normal allocation trace is exactly
\(b_{n,k}(z)=1_{[k,k+1)}(z)\), so
\(\sum_k b_{n,k}(z)=1\) for \(\mathcal H^1\)-a.e. point of `S_n`.
There is no cross-stratum incidence to estimate.  This supplies the concrete
trace/partition hypothesis needed by the tagged-law reassembly; it is not a
least-index allocation with an unexamined normal boundary.

## Local normal estimate and the displayed intrinsic integral

Fix `0 < rho < 1/2`.  On `|v| <= rho`, periodicity and the elementary sine
remainder give

\[
 |F(\Phi_n(z,v))|=|\sin(\pi v)|\ge 2|v|,
 \qquad
 |\sin(\pi v)-\pi v|\le (\pi^3\rho/6)|v|^2. \tag{S2}
\]

Thus the normal lower scale may be taken as `a=2`, the effective radius is
bounded below by a positive constant depending only on `rho`, and the
quadratic remainder constant is also uniform.  The tube chart has Jacobian
one.  Its real Gaussian prior distortion relative to the base point is

\[
 \sup_{|v|\le\rho}\frac{p(n+1/2+v,z)}{p(n+1/2,z)}
 \le D_n:=\exp\!\left(\rho|n+1/2|+\rho^2/2\right). \tag{S3}
\]

There is no tube overlap for the chosen `rho`, so `o_{n,k}=1`.  Consequently
the literal O2 `G_q` integrand on the tagged source is bounded by a fixed
constant (depending on `q,rho`) times

\[
 \frac{p(n+1/2,z)}{\pi}D_n.
\]

Its single tagged integral is finite because

\[
 \sum_{n\in\mathbb Z}\int_\mathbb R
 \frac{p(n+1/2,z)}{\pi}D_n\,dz
 = \frac{1}{\pi\sqrt{2\pi}}
 \sum_{n\in\mathbb Z}
 \exp\!\left(-\frac{(n+1/2)^2}{2}
        +\rho|n+1/2|+\frac{\rho^2}{2}\right)<\infty. \tag{S4}
\]

Equation (S4) is the literal coarea coefficient `p/J dH^1` from (S1),
multiplied by actual chart geometry.  It derives the countable cell masses
and their tails; it is not a separately supplied `Summable` sequence.  The
general Lean theorem
`P1NoncompactAtlasDerivedTail.lean` then applies *after* the local normal
integral has supplied the corresponding chart-mass inequality.

## Literal near-level complement and posterior tightness

Let `U_rho` be the union of the strip charts.  If `(x,z)` is outside it,
the distance from `x` to `Z+1/2` is at least `rho`; hence

\[
 |F(x,z)|\ge\sin(\pi\rho),
 \qquad |F(x,z)|^2\ge\sin^2(\pi\rho). \tag{S5}
\]

This proves the required **literal** sublevel inclusion
`F^{-1}((-sin(pi rho), sin(pi rho))) subset U_rho`; it is stronger than
claiming that a chart complement is negligible.  Write
\(\widetilde Z_\epsilon\) for evidence with the common Gaussian-kernel
prefactor omitted.  The target document's fully normalized evidence is
\((2\pi\epsilon^2)^{-1/2}\widetilde Z_\epsilon\), but that prefactor cancels
from every posterior ratio.  Therefore the kernel-free outside likelihood is
bounded by

\[
 \int_{U_\rho^c}p(x,z)e^{-|F(x,z)|^2/(2\epsilon^2)}dx\,dz
 \le e^{-\sin^2(\pi\rho)/(2\epsilon^2)}. \tag{S6}
\]

A single compact substrip around `(1/2,0)` and
`|sin(pi v)| <= pi|v|` give \(\widetilde Z_\epsilon\ge c\epsilon\) for all
sufficiently small positive `epsilon`, with a concrete `c>0`.  Equivalently,
the fully normalized kernel evidence is bounded below by a positive constant.
Combining this finite-head evidence bound with (S6) gives the actual
normalized posterior conclusion

\[
 \Pi_\epsilon(U_\rho^c)
 \le c^{-1}\epsilon^{-1}
 e^{-\sin^2(\pi\rho)/(2\epsilon^2)}\longrightarrow0. \tag{S7}
\]

The new posterior-complement wrapper in
`P1NoncompactAtlasDerivedTail.lean` formalizes exactly this last logical
conversion once the genuine evidence lower bound is supplied; it does not
insert such a lower bound into the atlas certificate.

## Resulting posterior-law check for this witness

All strata here have `m=r_*=1`.  Hence the candidate residual limiting
probability measure is the literal noncompact line mixture

\[
 \nu(dx\,dz)=\frac1\Lambda\sum_{n\in\mathbb Z}
   \frac{p(n+1/2,z)}{\pi}\,
   \delta_{n+1/2}(dx)\,dz,
 \qquad
 \Lambda=\sum_{n\in\mathbb Z}\int_{\mathbb R}
       \frac{p(n+1/2,z)}{\pi}\,dz.
 \tag{S8}
\]

The series defining \(\Lambda\) is finite and positive by (S4) with
`D_n` removed.  The exact strip allocation has the trace partition displayed
above, (S2)--(S4) provide the local COV/DCT and a single derived tail, and
(S7) removes the literal complement.  Applying the proof in
`O2P1TheoremLevelProof.md` therefore gives, for every bounded Lipschitz
\(f\),

\[
 \int f\,d\Pi_\epsilon\ \longrightarrow\ \int f\,d\nu.
 \tag{S9}
\]

This is an analytic validation of an **actual nonlinear, nonproper,
countably clean posterior law**, not just of a scalar evidence coefficient.
It is still a constant-codimension periodic example; it does not establish
the general variable-codimension coarea theorem claimed by P1.

## Boundary of what this witness establishes

This validates that the O2 conditions are nonempty on a genuinely nonlinear,
nonproper, countably clean fibre and that the correct `sqrt(det(A^*A))`
coefficient can be used without a free envelope.  It does **not** derive a
measurable normal frame for arbitrary clean strata, prove a general coarea
disintegration, handle variable codimension, or establish the general
bounded-Lipschitz posterior law.  Those are still the O2 closure tasks.
