# Coupled-Quartic Brenier Stationarity: Counterexample-First Calculation

Status: the quartic model, a quantitative Gaussian tail boundary, and an exact
all-amplitude cancellation of the *candidate* endpoint integrand are certified.
The actual OU-rectification endpoint derivative is **not** yet proved.
Symbolic exploration, handwritten derivation, Lean results, and missing
analytic obligations are separated below.

## 1. The target and the transport potential are different objects

Set

\[
Q(x,y)=x^2+xy+2y^2,
\qquad V(x,y)=\frac14Q(x,y)^2,
\]

and define the probability target

\[
d\nu_\eta(z)=Z_\eta^{-1}\exp[-U_\eta(z)]\,dz,
\qquad
U_\eta(z)=\frac12|z|^2+\eta V(z),\quad \eta>0.
\]

This is the requested minimal two-dimensional test. It is genuinely coupled:
`V(1,1)-V(1,0)-V(0,1)+V(0,0)=11/4`. Moreover,

\[
D^2V(z)[h,h]
=\frac12(\nabla Q(z)\cdot h)^2
+Q(z)(h_1^2+h_1h_2+2h_2^2)\ge0,
\]

because both quadratic forms are positive definite. Hence
`D²Uη ≥ I` globally for every `η≥0`; the target is smooth, nonseparable and
uniformly log-concave without a smallness proviso.

It is essential not to call `Uη` the Brenier transport potential. The Brenier
map from the standard Gaussian to `νη` is unknown. A second explicit family,

\[
T_\delta=\nabla\left(\frac12|x|^2+\delta V(x)\right)
=x+\delta\nabla V(x),
\]

is a globally monotone Brenier map to its *induced* target
`(Tδ)#γ₂`, but that induced target does not have density potential `Uδ`.
The explicit family is used only to test the endpoint algebra.

## 2. First target-strength derivative and the tail obstruction

Under the standard Gaussian, `E[V]=5`. If the true Brenier map for `νη`
has a differentiable weighted expansion

\[
T_{B,\eta}=\mathrm{Id}+\eta\nabla\psi+o(\eta),
\]

then the linearized pushforward equation is

\[
L\psi=V-5,
\qquad L=\Delta-x\cdot\nabla.
\]

The polynomial solution with zero constant is

\[
\begin{aligned}
\psi={}&-x^4/16-x^3y/8-5x^2y^2/16-11x^2/16\\
       &-xy^3/4-9xy/8-y^4/4-29y^2/16.
\end{aligned}
\]

Lean verifies the polynomial OU equation exactly. It also exposes an
unavoidable obstruction to a naive global Taylor proof. Along the `x` axis,

\[
\partial_{xx}\left(\frac12|x|^2+\eta\psi\right)
=1+\eta\left(-\frac34x^2-\frac{11}{8}\right).
\]

For every `η>0`, its value at `x=2/η` is negative. Thus the first-order
polynomial corrector is a valid Gaussian-Sobolev tangent but cannot be a
globally convex approximation uniformly over all space.

This obstruction can be quantified without treating it as a fatal weighted
error. The full entry is

\[
1+\eta\psi_{xx}(x,y)
=1-\frac{\eta}{8}(6x^2+6xy+5y^2+11),
\]

and the completed-square identity

\[
5(6x^2+6xy+5y^2)=(5y+3x)^2+21x^2
\]

implies negativity for every `y` whenever

\[
x^2>R_{\rm bad}^2(\eta)
:=\frac{40}{21\eta}-\frac{55}{21}. \tag{2.1}
\]

For `0<η<8/11`, this is a nonempty bad cylinder; for `η≥8/11`, strict
convexity has already been lost at the origin. If `X` is one standard Gaussian
coordinate, the nonconvex region's Gaussian mass is at least
`P(|X|>R_bad)`. Mills' ratio and

\[
-R_{\rm bad}^2/2=-\frac{20}{21\eta}+\frac{55}{42}
\]

give

\[
\gamma_2(\text{nonconvex region})
\ \ge\ \Theta\!\left(\sqrt\eta\,
e^{-20/(21\eta)}\right) \quad (\eta\downarrow0). \tag{2.2}
\]

There is also a useful bound in the other direction. The three Hessian entries
obey, for `r²=x²+y²`,

\[
|\psi_{xx}|\le\frac74r^2+\frac{11}{8},\quad
|\psi_{xy}|\le\frac74r^2+\frac98,\quad
|\psi_{yy}|\le\frac{35}{8}r^2+\frac{29}{8}.
\]

Using `2|ab|≤a²+b²` gives the deliberately conservative operator bound

\[
|h^TD^2\psi h|\le
\left(\frac{77}{8}r^2+\frac{29}{4}\right)|h|^2.
\]

Consequently, for `0<η<4/29`, the formal potential is strictly convex on every
ball with

\[
r^2<R_{\rm safe}^2(\eta)
:=\frac{8}{77\eta}-\frac{58}{77}. \tag{2.3}
\]

In two Gaussian dimensions, `P(r≥R)=exp(-R²/2)`. Since `∇ψ` is cubic,

\[
\|\eta\nabla\psi\,1_{\{r\ge R_{\rm safe}\}}\|_{L^2(\gamma_2)}^2
=O\!\left(\eta^{-1}e^{-4/(77\eta)}\right), \tag{2.4}
\]

using the exact incomplete-Gamma tail formula for Gaussian radial moments.
The right-hand side is smaller than every algebraic power of `η`. Therefore
tail nonconvexity **does not rule out** a Gaussian-weighted Brenier expansion:
it rules out only a global uniform `C²` expansion. Establishing the weighted
expansion still requires control of the unknown nonlinear remainder; (2.4)
cannot provide that missing theorem by itself.

## 3. OU-refresh endpoint calculation

For a smooth map `T`, put

\[
F_t=(1-t)\mathrm{Id}+tT,\quad B_t=DF_t,\quad A_t=B_t^{-1},
\quad h_t=T\circ F_t^{-1}.
\]

Refresh the source by
`X_c=sqrt(1-c)X+sqrt(c)W`, retain `Y=T(X)`, and rectify the coupling
`(X_c,Y)`. The heat-quotient calculation gives the following *candidate*
velocity derivative at `F_t(x)`:

\[
w_t(F_t(x))=\frac12DT\,A_t x
+\frac{1-t}{2}
\left[\Delta h_t+2Dh_t\nabla\log q_t\right](F_t(x)),
\]

where `q_t=(F_t)#γ₂`. Differentiating the endpoint ODE would then give

\[
\mathcal A_{\rm cand}(T)(x)
=\int_0^1 DT(x)A_t(x)w_t(F_t(x))\,dt. \tag{3.1}
\]

Equation (3.1) is not assumed as a theorem. Its promotion needs the remainder
and endpoint estimates listed in Section 6.

## 4. Exact all-amplitude cancellation of the candidate

Insert the explicit gradient family `Tδ=Id+δg`, `g=∇V`, into (3.1). At
fixed `x`, expand the algebraic integrand in `δ`. The order-zero term is

\[
J_t^{(0)}=(t-1/2)x,
\]

whose time integral vanishes. Using `Dg=D²V` and
`Δg=∇ div(g)`, the order-one term reduces without an endpoint assumption to

\[
J_t^{(1)}=(1-t)(3t-1)
\left[Dg(x)x-\frac12\nabla\operatorname{div}g(x)\right]. \tag{4.1}
\]

The time factor has the exact primitive

\[
\frac{d}{dt}\{-t(t-1)^2\}=(1-t)(3t-1),
\]

and the primitive vanishes at both endpoints. Therefore
`∫₀¹J_t^(1)dt=0`. For the selected quartic, the spatial vector in (4.1) is

\[
\frac12\begin{pmatrix}
6x^3+9x^2y+15xy^2-11x+6y^3-9y\\
3x^3+15x^2y+18xy^2-9x+24y^3-29y
\end{pmatrix}.
\]

Lean proves the temporal primitive, its interval integral, and cancellation
for both displayed components. More importantly, the calculation admits an
exact, nonperturbative closure.

At a fixed spatial point write

\[
H=D(T-\mathrm{Id}),\quad C=I+H=DT,\quad
B_t=I+tH,\quad A_t=B_t^{-1},\quad P_t=C A_t,
\]

and put `r_t=∇log det B_t`. Symmetry of `H` makes these matrix functions
commute. Four identities contain the whole cancellation:

\[
\begin{aligned}
P_t&=I+(1-t)HA_t,\\
\partial_t[(1-t)P_t]&=-P_t^2,\\
\nabla\operatorname{tr}P_t&=(1-t)\partial_t r_t,\\
\Delta h_t(F_t)&=A_t\nabla\operatorname{tr}P_t.
\end{aligned} \tag{4.2}
\]

The last line uses that `T` and `F_t` are gradients, so
`Dh_t(F_t)=P_t` is symmetric. Substitution into (3.1), with
`u_t=x+r_t`, gives the exact candidate integrand

\[
J_t=\frac12P_t^2x
+\frac{(1-t)^2}{2}P_tA_t\partial_t r_t
-(1-t)P_t^2A_tu_t.
\]

Define

\[
K_t=\frac{(1-t)^2}{2}P_tA_tu_t.
\]

Direct differentiation, using `∂tA_t=-A_tHA_t`, yields

\[
J_t=\partial_t\left[
K_t-\frac{1-t}{2}P_tx
\right]. \tag{4.3}
\]

The bracket is zero at both endpoints: at `t=1` both terms vanish, while at
`t=0`, `r_0=0`, `A_0=I`, and `P_0=C`, so the two terms are both `Cx/2`.
Thus

\[
\int_0^1J_t\,dt=0 \tag{4.4}
\]

for every smooth gradient diffeomorphism for which the displayed quantities
and endpoint limits are legitimate. This is the minimal exact-gradient
identity sought by the coefficient experiment: cancellation is not merely
true through `δ³`; it is algebraically all order. It proves
`A_cand(T)=0`, **not** that the true refresh derivative exists or equals the
candidate formula.

## 5. Symbolic and numerical exploration (not proof)

An independent SymPy expansion used

```text
A_t = (I+t δ Dg)^(-1),
grad log q_t(F_t(x))
  = A_t^T[-x-grad log det(I+t δ Dg)],
Dh_t(F_t(x))=(I+δDg)A_t,
```

and differentiated the last expression in `x` to form `Δh_t`. Exact rational
arithmetic returned zero after time integration at orders `δ`, `δ²`, and
`δ³`. At each order the computed primitive contained a factor `(t-1)²`, and
the first-order factor agreed with (4.1). Earlier automatic-differentiation
tests on a bounded trigonometric convex perturbation likewise produced terminal
residuals around numerical roundoff.

These observations are now only a cross-check of (4.3). They carry no proof
weight: the exact handwritten resolvent identity supersedes the finite CAS
series, and neither one justifies differentiating the conditional expectation
and endpoint ODE.

## 6. The irreducible analytic obligations

The quartic calculation identifies three specific missing steps. None may be
replaced by a stationarity, cancellation, or existence hypothesis.

1. **Degenerate heat-quotient remainder.** The conditional Gaussian variance
   is `(1-t)²c`; it degenerates as `t→1`. A pointwise expansion at fixed `t`
   is insufficient. One needs an integrable, endpoint-uniform remainder or a
   proved boundary-layer decomposition.
2. **Endpoint ODE differentiation.** The fundamental matrix
   `DT(DF_t)^{-1}` is the base variational propagator, but exchanging the
   `c` derivative with the nonautonomous flow requires uniform spatial growth,
   Jacobian, and domination estimates.
3. **True quartic-target Brenier map.** Equations (2.1)--(2.4) show that the
   formal nonconvexity is a beyond-all-orders Gaussian tail event, so it is
   compatible with weighted differentiability. They do not prove the needed
   weighted Monge--Ampère differentiability or control its nonlinear remainder;
   the explicit map `Tδ` still cannot be silently substituted.

Accordingly, F0 is **not refuted**, but it is also **not passed**. The honest
outcome is a sharper boundary: algebraic counterexamples are impossible for the
candidate formula at **every** amplitude, while the identification of that
candidate with the actual endpoint derivative, nonuniform weighted remainders,
and the `t→1` boundary layer are where an actual counterexample or proof can
still occur.

## 7. Relevance to FlowA

If the missing identity closes, OU noise should leave already-correct Brenier
gradient modes stationary to first order while damping rearrangement/coexact
modes; this is the mathematical premise behind channel-selective reflow. The
tail obstruction warns that rare, high-displacement molecular configurations
cannot be governed by a globally uniform Taylor controller. Any runtime use
must therefore combine the spectral policy with explicit tail/geometry
uncertainty and remain disabled until the actual derivative—not merely
`A_cand`—is proved.

## Certified artifact

`QuarticBrenierStationarity.lean` proves:

- positivity of the coupled quadratic and quartic Hessian form;
- the uniform Hessian lower bound for `Uη`;
- a premise-free nonseparability witness;
- the exact polynomial OU-corrector equation;
- failure of global convexity for the formal first-order Brenier potential;
- the first-amplitude time-kernel primitive and both quartic component
  cancellations.

`QuarticWeightedTail.lean` additionally proves:

- the completed-square bad-cylinder bound and its explicit threshold;
- the exact `exp(-20/(21η))` bad-cylinder exponent;
- positivity and exponent identities for the conservative safe-ball radius;
- the scalar resolvent identity
  `d[-(1-t)P_t]/dt=P_t²`, which is the spectral-mode core of (4.3).

Neither file declares a custom axiom or contains a `sorry` or `opaque`
declaration.
