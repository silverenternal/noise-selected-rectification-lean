# Nonperiodic uniformly-separated profile theorem

## 1. Precise class and what is genuinely new

Let `g : R -> R` be `C^3`, let `Z = g^{-1}(0)` be nonempty, and set

\[
F_g(x,y)=(y g(x),y(y-1)).
\]

The class used here is **not periodic**.  We require only the following
checkable facts about the actual residual `g`.

1. **One physical radius.**  There are `d,c,rho,eta>0` with
   \(\rho<d/4\) and \(\rho\le1/4\), such that
   \(|r-s|\ge d\) whenever distinct \(r,s\in Z\), and
   \[
   |g(r+u)|\ge c|u|\quad(r\in Z,\ |u|\le\rho).
   \]
2. **Literal exterior residual gap at the same radius.**
   \[
   \bigl[\forall r\in Z,\ \rho\le |x-r|\bigr]
   \Longrightarrow |g(x)|\ge\eta.
   \]

No atlas, enumeration, summable sequence, posterior tail estimate, evidence
asymptotic, limiting law, or change-of-variables conclusion is part of this
definition.  The class permits aperiodic root placements and aperiodic `C^3`
profiles; periodic simple-root profiles are one realization, not the main
object.

## 2. Main theorem (analytic statement)

Let \(\mu_{g,\varepsilon}\) be the genuine normalized posterior with standard
two-dimensional Gaussian prior and likelihood
\(\exp[-|F_g|^2/(2\varepsilon^2)]\).  Then

\[
\mu_{g,\varepsilon}\xrightarrow[\varepsilon\downarrow0]{\mathrm{BL}}
\nu_g,\qquad
\int\phi\,d\nu_g=
 \frac{\int_\mathbb R\phi(x,0)e^{-x^2/2}(1+g(x)^2)^{-1/2}\,dx}
 {\int_\mathbb R e^{-x^2/2}(1+g(x)^2)^{-1/2}\,dx}.
\]

For the pairwise disjoint physical cells
\(I_r=(r-\rho,r+\rho)\times(1-\rho,1+\rho)\),

\[
\mu_{g,\varepsilon}\!\left(\bigcup_{r\in Z} I_r\right)=O(\varepsilon).
\]

Thus the countable rank-two family is present in the exact zero fibre but is
selected out by the normalized posterior; the rank-one sheet remains with
the literal `prior / normal-Jacobian` density.  The theorem does not assert
that every noncompact clean fibre has this property.

## 3. Why the global estimate is derived rather than assumed

Uniform separation makes `Z` countable and gives a packing estimate.  Each
unit interval contains at most \(N_d=\lceil 1/d\rceil+1\) roots.  Hence

\[
 \sum_{r\in Z}e^{-r^2/4}
 \le N_d\sum_{k\in\mathbb Z}e^{-((|k|-1)_+)^2/4}<\infty.
\]

This is the only global countable-family estimate needed for the isolated
branches; it is a conclusion of physical separation and the Gaussian prior,
not an atlas weight supplied in advance.  The exact energy identities are

\[
|F_g(s,h)|^2=h^2\{g(s)^2+(h-1)^2\},
\]
\[
|F_g(r+u,1+v)|^2=(1+v)^2\{g(r+u)^2+v^2\}.
\]

The latter and coercivity give, uniformly in `r`, a lower bound
\(a(u^2+v^2)\).  Consequently each isolated cell contributes at most
\(C\varepsilon^2e^{-r^2/4}\), so all isolated cells are `O(eps^2)` before
normalization.  The sheet contribution is order `eps` by the literal normal
substitution `y=eps*u`.  The physical complement has a positive energy gap:
outside the sheet strip either `|y(y-1)|` is bounded below, or `y` is near
one and the exterior residual gap bounds `|g(x)|` below.  Its contribution
is exponentially small.  Dividing by the positive sheet evidence gives the
claim.

## 4. Formal status

`P1UniformlySeparatedCleanFibreClass.lean` now proves, without local axioms
or placeholders, the exact fibre decomposition, both physical normal forms,
the profile-uniform sheet bound, the two-normal lower bound, disjointness of
the geometric pieces, and exposure of the literal separation/exterior-gap
hypotheses.  The packing series and dominated-convergence posterior argument
are analytic obligations of the manuscript proof; they are deliberately not
misrepresented as already automated.

## 5. Relation to the certified-atlas theorem

The Lean certified-atlas theorem remains a different, reusable result:

\[
\text{single integrable geometric certificate + local chart limits + trace
reassembly + denominator convergence}
\Rightarrow \text{BL posterior law}.
\]

It derives the allocation tail and normalized law from those inputs.  It does
not presently derive the local chart limits, trace law, or denominator limit
from an arbitrary nonlinear `F`.  The nonperiodic profile theorem is a full
realization of the desired global mechanism in a concrete broad class; the
certified-atlas theorem identifies the additional ingredients required to
extend it to general nonlinear maps.

## 6. Periodic profiles are a corollary, not an added axiom

Suppose `g` is periodic with positive period, has a finite nonempty root
catalogue in one half-open period, and has nonzero derivative at every
catalogued root.  Distinct catalogue representatives and integer translates
are physically distinct (formally checked in `P1PeriodicProfileGeometry.lean`).
The finite catalogue on the circle has a positive minimum separation.  Uniform
continuity of `g'` on a compact period cell, together with the nonzero root
derivatives, gives one common radius `rho` and coercivity constant;
periodicity copies them to every root.  Choose it below one quarter of the
root separation.  Removing exactly these `rho` root intervals from the
compact period cell leaves a positive lower bound for `|g|`, which copies to
the literal exterior at the same radius.  Thus every periodic profile from the older theorem
belongs to the nonperiodic class above.  This is a derivation from the
periodic assumptions, not a claimed Lean constructor with unproved analytic
fields.
