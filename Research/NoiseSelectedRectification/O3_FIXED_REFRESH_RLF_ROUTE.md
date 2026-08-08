# Fixed-positive-refresh RLF route: exact scope and missing estimates

**Status (2026-08-05): an O3 support route, not an O3 theorem.**  This note
selects one concrete downstream route which can be prepared without claiming
that O2's nonlinear posterior-law theorem, a terminal dynamic-plan limit, or
an RLF has been proved.  It corrects the exponent bookkeeping needed for the
only proposed RLF upgrade.

## Chosen external result, checked at theorem level

The sole upgrade result is L. Ambrosio and A. Figalli, *On flows associated to
Sobolev vector fields in Wiener spaces: an approach à la DiPerna--Lions*,
Journal of Functional Analysis **256** (2009), no. 1, 179--214,
[doi:10.1016/j.jfa.2008.05.007](https://doi.org/10.1016/j.jfa.2008.05.007).
The author version is [arXiv:0803.1359](https://arxiv.org/abs/0803.1359).
Definition 1.1 is on pp. 1--2 and Theorem 1.2 is on pp. 2--3 of that version.
For (p,q>1), Theorem 1.2 requires, on one fixed time interval,

\[
 b\in L^1_tL^p(\gamma;H),\qquad
 b_t\in LD_H^q(\gamma;H),\qquad
 \|(\nabla b_t)_{\rm sym}\|_{L^q(\gamma)}\in L^1_t,
\]
\[
 \operatorname{div}_\gamma b\in L^1_tL^q(\gamma),\qquad
 \exp(\lambda[\operatorname{div}_\gamma b]_-)
 \in L^\infty_tL^1(\gamma),\qquad
 \lambda\geq \max\{p',q'\}T.
\]

Here `refresh` and the theorem's exponential parameter must never share the
letter `c`: below they are respectively \(\varepsilon\in(0,1)\) and
\(\lambda>0\).

## Precisely selected conditional theorem

For fixed \(\kappa\in\mathbb R\), \(0<\varepsilon<1\), and
\(0<T<1\), put

\[
 b_t(z)=\mathtt{posteriorVelocity}\;\kappa\;\varepsilon\;t\;z,
 \qquad 0\leq t\leq T,
\]

using the *same* calibrated Borel representative as M1--M3.  The intended
conditional conclusion is only:

> If AF-2.1--AF-2.5 below hold for this actual full-branch field with
> \(p=q=2\), then Theorem 1.2 supplies a unique \(L^2\)-regular flow on
> \([0,T]\) relative to standard planar Gaussian measure.

This is not an O3 conclusion: it is fixed refresh, preterminal, conditional
on estimates not yet established, and says nothing about the O2
\(\varepsilon\downarrow0\) posterior law or a terminal path-law limit.

## What is already a usable input

`RadialTwistRLFTimeIntegrability.lean` proves, for the unmodified quotient,
joint product-space (L^2((dt\vert_{[0,T]})\otimes\gamma)) integrability.
Its proof uses joint continuity of the clamped representative and the actual
uniform affine bound

\[
 \lvert b_t(z)\rvert\leq A+B\lvert z\rvert \quad (0\leq t\leq T).
\]

This is enough for the following **handwritten, standard Fubini/DCT bridge**,
which is not yet represented as an `Lp`-valued Lean object:

1. Pointwise joint continuity plus the square-integrable dominating function
   \(2(A+B\lvert z\rvert)\) makes
   \(t\mapsto[b_t]\) strongly continuous, hence strongly measurable, into
   \(L^2(\gamma;\mathbb R^2)\).
2. Tonelli gives
   \(\int_0^T\|b_t\|_2^2dt=\|b\|_{L^2(dt\,d\gamma)}^2\).
3. Cauchy--Schwarz gives
   \(\int_0^T\|b_t\|_2dt\leq\sqrt T\,\|b\|_{L^2(dt\,d\gamma)}\).

Thus AF-2.1 below has a complete analytic derivation from existing checked
inputs, although its Bochner-space packaging still needs either a dedicated
Lean formalization or a manuscript proof checked independently.  This does
not repair any derivative, divergence, compression, or O2 gap.

## Exact closure rows

| ID | Required proof for this exact field | Current status | Acceptance evidence |
| --- | --- | --- | --- |
| AF-2.1 | The preceding (L^1_tL^2_\gamma) bridge for the calibrated representative. | Analytically derivable; Lean has the joint product (L^2) input, not the `Lp`-valued map. | A short handwritten Fubini/DCT proof plus a dedicated Lean `Lp`-valued theorem, or an explicit formalization boundary in the paper. |
| AF-2.2 | Global Gaussian weak derivative of the full quotient and \((Db_t)_{\rm sym}\in L^1_tL^2_\gamma\). | Open. Local `fderiv` certificates do not identify a weak derivative. | One global source-integral differentiation theorem, an integrable tail majorant retaining the full denominator, and an integration-by-parts identification. |
| AF-2.3 | \(\operatorname{div}_\gamma b\in L^1_tL^2_\gamma\). | Open; the existing `L^1` reduction is deliberately insufficient. | See the exponent correction below. |
| AF-2.4 | \(\exp(\lambda[\operatorname{div}_\gamma b]_- )\in L^\infty_tL^1_\gamma\) for one displayed \(\lambda\geq2T\). | Open. | A global negative-divergence upper bound or an exact Gaussian exponential calculation, uniform in (t\in[0,T]). |
| AF-2.5 | Apply Theorem 1.2 to the exact Borel representative, then compare that RLF's induced plan with the existing AGS M3 plan on the identical cylinder. | Blocked by AF-2.2--AF-2.4. | Matching field modulo (dt\,d\gamma)-null sets, matching initial reference law, and a uniqueness-based path-law comparison. |

## The necessary (L^2) divergence correction

For the planar standard Gaussian,

\[
 \operatorname{div}_\gamma b_t
 =\operatorname{tr}(Db_t)-z\mathbin\cdot b_t(z).
\]

The present Lean reduction from (Db_t\in L^2(\gamma)) and
\(b_t\in L^2(\gamma)) legitimately yields only
\(\operatorname{div}_\gamma b_t\in L^1(\gamma)\), because
\(z\cdot b_t\) is then controlled by Cauchy--Schwarz.  That does **not**
meet AF-2.3 when (q=2).  The non-circular target is instead

\[
 Db_t\in L^2(\gamma),\qquad b_t\in L^4(\gamma)
 \quad\Longrightarrow\quad
 \operatorname{div}_\gamma b_t\in L^2(\gamma),
\]

since the affine bound already gives (b_t\in L^4(\gamma)) uniformly on
the fixed cylinder and Gaussian coordinate functions lie in (L^4(\gamma)).
The remaining hard part is the **global full-quotient** (L^2) derivative
bound and its weak-derivative identity; it may not be replaced by local-ball
bounds.  Once that is proved, use the uniform affine (L^4) estimate and
Fubini to obtain AF-2.3 in time.

This correction narrows the real next theorem: prove a Gaussian-tail
derivative estimate strong enough for the actual denominator, rather than
trying to invoke Ambrosio--Figalli from an (L^1) divergence statement.

## Relation to O2, terminal dynamics, and O4

Even a completed AF-2.1--AF-2.5 package would only establish a fixed
\((\varepsilon,T)\) RLF.  It would not prove the O3 terminal dynamic-plan
limit, because that needs a common action/tightness estimate and a joint
\(\varepsilon\downarrow0,\,T\uparrow1\) advected remainder for the full
posterior law furnished by O2.  It would also not satisfy the O3 sharpness
requirement: a separate actual-posterior parameter family must distinguish
the strongest valid conclusion from a weaker one.

Accordingly, this note adds no completed item to O2, O3, or O4.  It should be
read together with `O3O4DependencyAcceptance.md`; that file remains the
authoritative completion gate.  The only newly fixed fact is the correct
AF-2.3 exponent requirement and the corresponding non-circular proof route.
