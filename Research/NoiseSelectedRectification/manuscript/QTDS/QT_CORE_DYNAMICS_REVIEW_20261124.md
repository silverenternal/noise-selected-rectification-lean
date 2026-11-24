# Core dynamics proof review — 2026-11-24

Scope: frozen-candidate statements and proofs as reproduced in `working-review-draft/main.tex` for the bounded-profile exact basin, the finite-window even/odd path theorem, and the two first-entrance theorems. I checked the scalar algebra, claimed quantifiers, the specific limit passages, and the link to the previously established normal-coordinate law. That selection law and its analytic proof are taken as an explicit predecessor, not re-audited here. The new QT12 parameter family is outside this review. This note is an internal mathematical review, not an independent human review or a certification of the final manuscript.

## Assessment

No counterexample or fatal logical gap was found in the checked statements under their displayed hypotheses. The baseline arguments are coherent, including the cancellation of the two-step factor in the time normalization, the initial fibre burn-in, and the `q_eps` rounding in the sub-noise lower bound. Several justifications and quantifiers can be made more explicit for a skeptical reader; they are identified below. The probability-law predecessor, manuscript integration, and independent expert review remain distinct.

## 1. Exact basin and two parity limits

For `p(y)=y(y-1)`, `p²(y)=y(1-2y²+y³)` exactly. On `(0,1)` the multiplier is strictly between 0 and 1, and the only limit of the decreasing positive even subsequence is 0, since `p²(y)=y` means `y=0` or `y=2`. For `(1,2)`, `0<p(y)<y`; if the decreasing orbit never entered `(0,1)`, its limit would be a fixed point in `[1,2)`, but the scalar fixed points are 0 and 2. The point 1 enters 0; `(-1,0)` maps into `(0,2)`. At the exterior boundary `p(-1)=p(2)=2`, while outside `[-1,2]` the orbit escapes after at most one step. Consequently the scalar basin is exactly `(-1,2)`. For bounded `g`, `|x_{n+1}|<=||g||_infinity |y_n|` supplies the planar implication, and the converse follows from the base coordinate. Global boundedness is essential to this proof's sufficiency, and the statement correctly assumes it.

For `|y_0|<1/2`, the two-step multiplier is positive and at most 1, so even magnitudes decrease. Odd magnitudes are at most `3/2` times their preceding even magnitudes, giving `|y_n|<=3/4`; hence `|x_n|<=3||g||_infinity/4` for all `n>=1` (the first iterate is even smaller). The bound is on the orbit *after* the first iterate and does not constrain the arbitrary `x_0`; the statement is correct.

For an orbit not hitting zero, after entering a small neighborhood its even signs stabilize. If `z_k=y_{2k}`, then `z_{k+1}^{-2}-z_k^{-2}->4`; Cesàro gives `z_k^{-2}/k->4`. Thus `sqrt(2k)y_{2k}->sigma/sqrt(2)` and `n y_n²->1/2`; the odd sign is opposite. The fibre ratio `x_n/y_n=g(x_{n-1})/(y_{n-1}-1)->-g(0)` is legitimate only after excluding captured base values, as the manuscript does. The exact `E` classification is not needed for this argument: finiteness of every polynomial inverse level suffices to prove countability. The separate QT11 candidate gives a stronger classification but is not assumed here.

**Minor editorial repair:** in the basin proof the sentence “the only fixed points are 0 and 2” refers to `p`, while the later fixed-point check in the two-step proof refers to `p²`; explicitly identifying which map is meant would remove ambiguity. This is not a mathematical defect.

## 2. Finite-window paths and burn-in

Set `W_j=eps^{-1}p^{2j}(eps u)`. For `|u|<=R` and sufficiently small `eps`, the exact recursion is `W_{j+1}=W_j-2 eps² W_j³+eps³ W_j⁴`, with `|W_j|<=R` uniformly for all `j`. Gronwall on `j eps²<=T` compares this with `V'=-2V³`, `V(0)=u`, and yields `O(eps)` uniformly on compact `u`. Since the actual iteration time is `n eps²=2j eps²`, `V_u(j eps²)=u/sqrt(1+2(n eps²)u²)`, exactly the announced `Phi_t` for `Phi'=-Phi³`. The odd identity `eps^{-1}p(eps W_j)=-W_j+eps W_j²` has the right opposite sign, including at `u=0`.

Because `g` is bounded, `x_1=O(eps)` uniformly even with unrestricted `x_0`. For all `n>=2`, continuity at zero and the displayed division-free identity give `eps^{-1}(x_n+g(0)y_n)->0`, uniformly for bounded `u` and all relevant times. Starting at `2j+2` and `2j+3` is therefore necessary and sufficient for a uniform `t=0` path statement; there is no hidden division by a potentially zero base coordinate. The shifts in their actual iteration times relative to `2j eps²` are at most `3eps²`, negligible on bounded `u` by a uniform bound on `|partial_t Phi|`. Linear interpolation adds `o(1)` because the limit is uniformly time-Lipschitz there.

Joint weak convergence follows from the cited predecessor `(X_0,Y_0/eps)=> (S,U)`, bounded-`u` uniform convergence of the deterministic paths, tightness, and the continuous-map theorem. Passing to the unconditioned family uses the total variation distance between `mu(.|A)` and `mu`, equal to `mu(A^c)->0`; it does **not** assert fixed-noise convergence outside the basin.

**Minor clarification:** define interpolation at the endpoint `T` using the first grid value beyond `T` when `T` is not a mesh point. The existing proof already uses a slightly larger fixed time window and hence supplies that value, but a reader should not have to infer the endpoint convention. Mark all big-O constants as uniform in unrestricted `x_0` only after the two-step burn-in.

## 3. Shrinking target `a eps`

Under basin conditioning, `T_{eps,a}` is finite since every base orbit in `(-1,2)` tends to 0. For each limiting `u` with `|u|<a`, every sufficiently close scaled starting value is already in the target. For `|u|>a`, `|Phi_t(u)|` is continuous and strictly decreases through `a` at the unique time `h_a(u)=(a^{-2}-u^{-2})/2`. The uniform finite-window base approximation controls **all** prior discrete indices, so for a sequence `u_eps->u` the first crossing is squeezed on both sides of `h_a(u)`; no monotonicity of the one-step absolute values is needed. The exceptional boundary `u=±a` is null under the continuous normal marginal, so the extended continuous mapping/compact-truncation argument is valid. The density of `U` makes `P(h_a(U)=0)=P(|U|<=a)>0` and puts the support in `[0,(2a²)^{-1}]`.

**Quantifier/atom distinction:** weak convergence of entrance times alone does not automatically imply convergence of probabilities at the atom 0. Here that additional convergence follows separately because `T_{eps,a}=0` iff `|Y_0/eps|<=a`, and the two boundary points have zero limiting mass. This matters if the new QT03 figure is described as a limit of finite-noise zero-time probabilities; its current limiting-law interpretation is already valid.

**Minor proof clarification:** the sentence “for `|u|<a` the entrance time is zero for all sufficiently close initial normal coordinates” means close to this *fixed* `u`, not uniformly over the entire open interval. For the crossing squeeze choose a fixed finite `T>h_a(u)` and first handle `0<delta<h_a(u)`; larger `delta` is automatic for the lower bound.

## 4. Sub-noise target `h_eps=o(eps)`

For `delta<=|u|<=R`, no even iterate hits zero and `|z_j|<=eps R`. Taylor expansion of the reciprocal-square increment gives `z_{j+1}^{-2}-z_j^{-2}=4+O_R(eps)` uniformly for **every** step. At `n=m_eps^±` or `q_eps`, `n` is asymptotic to `(1/2±eta)h_eps^{-2}` and `n eps²->infinity`; the initial term `eps^{-2}u^{-2}/n` vanishes uniformly because `h_eps/eps->0`. The summed error is relative `O_R(eps)`, independent of how rapidly `h_eps` decreases. At an odd index, the factor `|1-z_j|=1+O(eps R)` preserves the same limit. Thus `|p^n(eps u)|/h_eps -> (1±2eta)^{-1/2}` uniformly on the annulus.

For the no-earlier-hit direction, the chosen `q_eps=2 ceil(m_eps^-/2)` is the first even index **not smaller than** `m_eps^-`. Every even value up to the lower time is at least the absolute value at `q_eps`, while every preceding odd value is at least `(1-eps R)` times its preceding even value. Since the asymptotic at `q_eps` is strictly above one, *all* earlier values exceed the target. The upper time is below target. Letting `eta` tend to zero proves the limit uniformly on each annulus. Tightness and absence of a normal-coordinate atom at zero remove the annulus restriction. On `A^c`, any specified measurable finite or extended-time convention only alters probabilities by at most `mu(A^c)->0`, so the unconditioned claim is valid for the simultaneous small-noise limit.

**Quantifier suggestion:** explicitly state that the convergence in probability is evaluated under the `eps`-dependent initial laws, e.g. for every `eta>0`, `mu_{g,eps}^A(|h_eps² T_{eps,h_eps}-1/2|>eta)->0`. This avoids implying that all random variables have already been realized on a common probability space.

## Remaining proof dependencies

- The `H_g` theorem and `mu(A^c)->0` are used as established inputs; their normalization, global selection, root tails, and external review are outside this note.
- Neither path theorem is a fixed-positive-noise stochastic dynamics result, and the supercritical conclusion does not extend to a time window containing zero.
- The detailed scalar-capture classification, new QT02/QT03/QT12 material, publication novelty, external references and Online Resource 1 are not proved by this review.
