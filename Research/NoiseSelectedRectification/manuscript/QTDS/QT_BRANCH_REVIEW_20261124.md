# QT02–QT03: branch criterion and same-local-dynamics example

Status: mathematical working proof for integration and independent review; no claim of independent human verification or novelty. The task table mentions earlier fragments, but `working-review-draft/` and those fragments were absent when checked on 2026-11-24. The expressions below start from `upload-candidate/main.tex`. They do not require the original uniform simple-root hypotheses except where explicitly stated.

## QT02. Two-branch law for a continuous profile

Let `g: R -> R` be continuous and finite everywhere, let `X` be standard Gaussian, and write

\[
 A=\mathbb E[(1+g(X)^2)^{-1/2}]>0,\qquad
 B=e^{-1/2}\mathbb P(g(X)=0)\ge0.
\]
Let `μ_ε` and `Z_ε` be exactly the paper's standard-Gaussian-prior residual-weighted probability and normalizer. For any fixed `0<δ<1/2`, set `T0={|y|<δ}` and `T1={|y-1|<δ}`. Then

\[
 Z_\varepsilon/\varepsilon\to A+B,
\]

and `μ_ε` converges weakly to the probability measure

\[
 {1\over A+B}\left[
 {\varphi(x)\over\sqrt{1+g(x)^2}}\,dx\,\delta_0(dy)
 +e^{-1/2}\mathbf 1_{\{g(x)=0\}}\varphi(x)\,dx\,\delta_1(dy)
 \right], \quad \varphi(x)=(2\pi)^{-1/2}e^{-x^2/2}.
\]
Consequently the sheet `y=0` has all the limiting probability if and only if `P(g(X)=0)=0`. In particular, a positive-measure zero set gives two positive branch weights `A/(A+B)` and `B/(A+B)`; the law on the second branch need not be atomic in `x`.

**Proof.** In `T0`, substitute `y=εu`. The scaled integrand is pointwise convergent and bounded by `C φ(x) exp[-(1-δ)^2 u^2/2]`; dominated convergence gives the displayed sheet measure and its coefficient A. In `T1`, set `y=1+εv`. The scaled integrand is bounded by `C φ(x)exp[-(1-δ)^2v²/2]`. For fixed x,v, its factor `exp[-(1+εv)²g(x)²/(2ε²)]` tends to `1_{g(x)=0}`; dominated convergence gives the displayed second-branch measure and B. On the complement of the two fixed bands, `|y(y-1)|` is bounded below by a positive δ-dependent constant, so its entire contribution is exponentially small, uniformly in x, using the Gaussian prior. The same calculations hold against bounded continuous test functions. Divide by the positive limiting normalizer.

## QT02. Sharp criterion for the *whole* second band

For every continuous profile and every fixed `δ∈(0,1/2)`,

\[
 \mu_\varepsilon(T_1)=O(\varepsilon)
 \quad\Longleftrightarrow\quad
 \mathbb P(|g(X)|\le t)=O(t)\quad(t\downarrow0).
\]
This concerns the entire band `T1`, not the paper's smaller union of fixed root cells. Quantities and constants may depend on g and δ.

**Proof.** Put `G=|g(X)|` and denote the unnormalised mass of `T1` by `I_ε`. The substitution `y=1+εv`, the bounds `1-δ≤y≤1+δ` and boundedness above and below of `φ(y)` on the band give fixed positive constants `c_i,C_i` such that, for all sufficiently small ε,

\[
 c_1\,\mathbb E e^{-C_1G^2/\varepsilon^2}
 \le I_\varepsilon/\varepsilon
 \le C_2\,\mathbb E e^{-c_2G^2/\varepsilon^2}.
\]
For the lower inequality restrict to `|v|≤1`, which lies inside the band for small ε; for the upper inequality integrate the dominating normal Gaussian over all v. Since `Z_ε/ε -> A+B>0`, the bound `μ_ε(T1)=O(ε)` is equivalent to the same order for the left side of these estimates.

The lower bound and `e^{-C_1G²/ε²}≥e^{-C_1}1_{G≤ε}` prove necessity. For sufficiency, suppose `P(G≤t)≤Kt` for `0<t≤t0`. For any c>0,

\[
 \mathbb E e^{-cG^2/\varepsilon^2}
 =\int_0^\infty 2cs e^{-cs^2}\,\mathbb P(G\le\varepsilon s)\,ds
 \le CK\varepsilon+e^{-ct_0^2/\varepsilon^2}.
\]
The identity follows by writing the exponential as an integral from `G/ε` to infinity and applying Tonelli; the inequality splits at `s=t0/ε`. This proves sufficiency, including the case of an atom at zero (which violates the small-ball condition).

For `g_k(x)=x^k/\sqrt{1+x^{2k}}`, integer `k≥2`, the exact inversion for `0<t<1` is

\[
 |g_k(x)|\le t \iff |x|\le \left({t\over\sqrt{1-t^2}}\right)^{1/k}.
\]
Therefore `P(|g_k(X)|≤t)=Θ(t^{1/k})`. The same Gaussian-transform argument, with matching lower bound, yields `μ_ε(T1)=Θ(ε^{1/k})`. These profiles are smooth and bounded but violate the original uniform simple-root condition at zero; they are not counterexamples to the original theorem.

For the paper's separated roots and common linear lower bound in root neighborhoods, together with the exterior positive gap, the small-ball set for small t lies in the union of intervals of radius `t/c` about the roots. Gaussian packing of a uniformly separated root set bounds their total Gaussian mass by `C t`. Hence the existing assumptions imply the stronger whole-band `O(ε)` claim. This is not a necessary condition for selection, which only requires the zero set to have zero Gaussian measure.

**Scope for dynamics.** When `P(g(X)=0)=0`, the normal-coordinate law `H_g` follows by the same two-band argument: the mass outside `T0` is `o(ε)` before normalization, and the paper's dominated convergence on `T0` applies. For the existing subsequent path and entrance theorems one must also check the theorem-specific boundedness/continuity and dynamical assumptions; this note does not silently generalize each of their statements.

## QT03. Identical local map but different finite-time laws

Choose `g1(x)=sin(πx)` and a nonzero `χ∈C_c^∞((1/4,1/3))` with `χ≥0`; define `g2=(1+χ)g1`. They coincide on a neighborhood of 0 and have exactly the same zero set `Z`, since `1+χ≥1`; their residual maps `F_{g_i}(x,y)=(yg_i(x),y(y-1))` therefore coincide in a neighborhood of `(0,0)` and have exactly the same entire preimage fibre of `(0,0)`. Both are smooth, globally bounded, and meet the paper's root separation, uniform simplicity and exterior-gap conditions: at every integer the bump vanishes on a neighborhood, while `|g2|≥|g1|` gives the same exterior gap. The second profile need not be periodic, which the existing theorem does not require.

The argument also works for a smooth bump with support contained in the
closed interval `[1/4,1/3]`. The plotted bump has that closed support,
rather than compact support inside the open interval; its positive
multiple satisfies the same required separation from every integer.

Let `A_i=E[(1+g_i(X)^2)^(-1/2)]`. On an open subset of the bump support, `|g2|>|g1|>0`; elsewhere `|g2|≥|g1|`. The Gaussian density is strictly positive, so `0<A2<A1`. From the manuscript's normal law,

\[
 f_i(u)={1\over\sqrt{2\pi}A_i}
 \mathbb E\!\left[e^{-\tfrac12(1+g_i(X)^2)u^2}\right],
 \qquad f_i(0)={1\over\sqrt{2\pi}A_i}.
\]
Thus `f2(0)>f1(0)`. Both densities are continuous by dominated convergence, so for all sufficiently small `a>0`,

\[
 \mathbb P(|U_2|\le a)>\mathbb P(|U_1|\le a).
\]
For each finite `t≥0`, `Φ_t(u)=u/√(1+2tu²)` is strictly increasing and maps R homeomorphically onto its image. Consequently the distributions of `Φ_t(U_1)` and `Φ_t(U_2)` differ: their pullbacks under the inverse would otherwise identify the distinct laws of `U_i`. The signed normal coordinate is the *same observable* in both laws. The stated manuscript path theorem applies to both profiles, and `g1(0)=g2(0)=0`, so their limiting vector trajectories have the same deterministic vector multiplier but different laws.

The paper's shrinking-target entrance limit at fixed threshold `a` has atom at time zero equal to `P(|U_i|≤a)`; the preceding strict inequality shows distinct atom weights for sufficiently small fixed a. This uses the exact event from the existing entrance theorem, not a claim about an arbitrary entrance observable. A bump constant and explicit χ still need to be fixed and used consistently if a numerical figure is added.

## Integration and review boundaries

- The criteria above extend the selection statement, while the `g_k` example is outside the original admissible class. Clearly distinguish these claims and their hypotheses from all existing profile-class statements.
- State the zero-set and *whole-band* endpoints explicitly; do not identify whole-band mass with the root-cell mass.
- QT03 proves a dynamical difference through the already stated path/entrance results; it does not establish a distinct local normal form or a general stochastic process.
- The original plan requests literature comparison and independent review. This working derivation and the multi-agent check do not supply an external human sign-off, journal-level novelty, a checked illustration, or a compiled manuscript.
