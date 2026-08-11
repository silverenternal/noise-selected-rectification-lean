# N1/A4 local normal-Jacobian cancellation lemma

## Role

This is the paper-level local calculation connecting the checked fixed-slice
area node (A3) to normal rescaling (A4). A residual coordinate frozen at a
cell centre must **not** be identified pointwise with the intrinsic normal
Gram of the original forward map. The two quantities cancel in different
parts of the likelihood calculation.

The lemma is finite-dimensional and local. It neither supplies a countable
tail bound nor changes the fixed-slice area-formula boundary.

## Statement

Let `E` and `Y` be Euclidean spaces, \(F:E\to Y\) be \(C^1\), and work in
one regular literal NSR-S stratum cell. In an actual rank-selected inverse
chart write

\[
  \Xi:(r,u)\in U_R\times U_K\longmapsto z\in E,
  \qquad \tau(u)=\Xi(0,u),
\]

where the first coordinate is the frozen projected residual \(R\), so
\(R\circ\Xi(r,u)=r\). At \(z=\tau(u)\), the verified local-fibre and
regularity conditions are

\[
 F(\tau(u))=F_*,\qquad
 \operatorname{range}D\tau(u)=\ker DF(\tau(u))=\ker DR(\tau(u)). \tag{C1}
\]

The last equality is exactly the owned-ball result
`exists_owned_range_fderiv_inverseTangentSlice_eq_forward_ker_ball`, together
with the checked frozen/true kernel equality. Let

\[
 N_u=(\ker DF(\tau(u)))^\perp,
 \quad J_\tau(u)=\operatorname{normDet}D\tau(u),
\]
\[
 J_R(u)=\operatorname{normDet}(DR(\tau(u))|_{N_u}),
 \quad J_F(u)=\operatorname{normDet}(DF(\tau(u))|_{N_u}). \tag{C2}
\]

For the metric-coherent `WithLp 2` inverse used by the square-COV node, the
same C1 transition is now a separately checked interface rather than an
implicit transport from the raw product chart.  The theorem
`range_fderiv_localInverse_tangentBlock_eq_forward_ker_of_kernel_eq` takes
the literal same-point equality \(\ker DR(z)=\ker DF(z)\) and returns
equality of the Euclidean inverse tangent block with \(\ker DF(z)\); its
companion
`fderiv_forward_comp_fderiv_localInverse_tangentBlock_eq_zero_of_kernel_eq`
proves the corresponding \(DF\,D_u\Xi=0\).  Thus the C4 calculation below
may use true forward tangency, but it still must establish the normal metric
factor and its analytic integral on the **same** cell.

All factors are positive after the existing local shrinking. Then

\[
 \left|\det D\Xi(0,u)\right|=\frac{J_\tau(u)}{J_R(u)}, \tag{C3}
\]

and for \(M_u=DF(\tau(u))D_r\Xi(0,u)\),

\[
 \operatorname{normDet}M_u=\frac{J_F(u)}{J_R(u)}. \tag{C4}
\]

Consequently

\[
 \frac{|\det D\Xi(0,u)|}{\operatorname{normDet}M_u}
 =\frac{J_\tau(u)}{J_F(u)}. \tag{C5}
\]

No frozen normal coefficient remains in (C5).

## Proof

Set \(A_u=D_u\Xi(0,u)\), \(B_u=D_r\Xi(0,u)\), and
\(T_u=\ker DF(\tau(u))=\ker DR(\tau(u))\). Differentiating
\(R\circ\Xi(r,u)=r\) gives

\[
 DR\,A_u=0,\qquad DR\,B_u=I. \tag{C6}
\]

By (C1), the range of \(A_u\) is \(T_u\). Project the second identity in
(C6) onto \(N_u=T_u^\perp\). Because \(DR\) vanishes on \(T_u\),

\[
 P_{N_u}B_u=(DR|_{N_u})^{-1}. \tag{C7}
\]

Replacing \(B_u\) by its normal projection does not change the exterior
volume of the combined columns \((B_u,A_u)\): the removed component lies in
the span of \(A_u\). Orthogonal factorisation therefore gives

\[
 |\det D\Xi(0,u)|
 =\operatorname{normDet}A_u\,
   \operatorname{normDet}(P_{N_u}B_u)
 =J_\tau(u)J_R(u)^{-1},
\]

which proves (C3). Differentiating \(F\circ\tau\equiv F_*\) gives
\(DF\,A_u=0\). Thus

\[
 M_u=(DF|_{N_u})(DR|_{N_u})^{-1}.
\]

Both normal spaces have the same finite dimension by (C1), so metric
determinant multiplicativity proves (C4), and (C5) follows.

The proof does **not** claim \(J_R=J_F\). Typically
\(J_R=J_F J(P_{N_u}|_{N_x})\). The J2 projector theorem controls that factor
on finite heads, but cancellation (C5) itself is exact.

## Rescaled Gaussian consequence

Let \(C\subset U_K\) be one compact owned tangent cell and \(\rho\) a
continuous prior density. Under the local uniform Taylor/DCT hypotheses
represented by the closed-grid certificate, make \(r=\varepsilon v\) in the
physical integral. The C\(^1\) ambient change-of-variables theorem and the
normal Gaussian integral give

\[
\begin{aligned}
 &\varepsilon^{-q}
 \int_{\Xi(\varepsilon V\times C)}\phi(z)\rho(z)
 e^{-\|F(z)-F_*\|^2/(2\varepsilon^2)}dz\\
 &\quad\longrightarrow
 (2\pi)^{q/2}\int_C
 \phi(\tau(u))\rho(\tau(u))\frac{J_\tau(u)}{J_F(u)}du,
 \tag{C6'}
\end{aligned}
\]

where \(q=\dim U_R\). The normal integral contributes
\((2\pi)^{q/2}/\operatorname{normDet}M_u\), while the physical chart
contributes \(|\det D\Xi|\); (C5) is their exact cancellation. Normal
exhaustion is legal only after the same `closedGridDerivedIntrinsicGq`
majorant controls compact and tail pieces. This is still N2 work.

Applying the injective fixed-slice area formula on the checked compact cell
yields

\[
 \int_C \phi(\tau(u))\rho(\tau(u))\frac{J_\tau(u)}{J_F(u)}du
 =\int_{\tau(C)}\phi(z)\rho(z)J_F(z)^{-1}
 \,d\mathcal H^{\dim C}(z). \tag{C7'}
\]

So the local limiting coefficient is precisely \(d\mathcal H/J_F\), with
no chart-centre freezing.

## Checked and external boundary

Lean checks the inverse chart, literal ownership, compact slice cell, slice
metric Jacobian, normal Gram fields, and the complete pointwise C3 derivative
factorisation.  At every qualified Euclidean chart point it proves

\[
 D\Xi(q)=\mathcal A_B\circ(N_B^{-1}\times T_q)
 \circ\operatorname{Shear}_{S_q},
 \qquad
 \operatorname{normDet}D\Xi(q)=J_R(q)^{-1}\operatorname{normDet}T_q.
\]

Here the shear parameter is constructed from the actual off-diagonal block,
both the shear and the normal/kernel assembly have unit volume, and \(T_q\)
is a live tangent equivalence rather than a rank-only proxy.  The checked
theorem is
`normDet_fderiv_localInverse_eq_inv_normalGram_mul_tangent`; it uses only
standard Lean foundations and no local frame, auxiliary atlas, or frozen
coefficient.

The forward-after-normal-inverse half of C4 is now checked separately in
`P2NSRSForwardResidualNormalCancellation`.  Its theorem
`normDet_forward_comp_frozenResidualNormalRightInverse_eq_forward_over_residual`
starts from the literal same-point identity \(\ker DR(z)=\ker DF(z)\), uses
the Gram-projected normal block that the inverse chart actually supplies, and
proves the exact factor \(J_F(z)/J_R(z)\).  Thus neither C3 nor C4 is left as
a paper-only determinant slogan.  What remains external/analytic is the
nonlinear normal integration and the fixed-slice Hausdorff change of
variables below.

The compact normal analytic atom is also now concrete.  On every fixed
intrinsic normal closed ball, `P2NSRSCompactNormalDCT` proves dominated
convergence for the literal rescaled residual likelihood, and its
`...mul_continuous_to_linear` theorem preserves an arbitrary continuous
slice weight.  The normal Gaussian envelope and the Taylor threshold are
both F-derived.  This is exactly the compact-head input for a prior/test or
fixed-slice Jacobian factor; it is not yet the two-variable inverse-chart
transport \(\Xi_i(\varepsilon v,u)\), nor does it exhaust the normal tail.

The first chart-validity part of that transport is now checked as well.
`exists_uniform_scaled_compact_owned_euclideanLocalInverseCell` obtains the
threshold \(\varepsilon_0=r/(M+1)\) from the *same* compact owned Euclidean
cell radius \(r\): every coordinate displacement with \(\lVert v\rVert\le M\)
satisfies \(q_0+\varepsilon v\in C\) for
\(0\le\varepsilon\le\varepsilon_0\).  Thus the future parameterized
integral cannot silently leave the chart while applying its local estimates.
The next proof obligation is not chart membership but a uniform two-variable
Taylor and live-Jacobian bound on that retained compact cell.

The fixed-base rescaling itself is now a checked differential fact rather
than an informal substitution.  `P2NSRSEuclideanInverseRescaling` proves

\[
  \varepsilon^{-1}\bigl[\Xi(q_0+\varepsilon v)-\Xi(q_0)\bigr]
  \longrightarrow D\Xi(q_0)v
  \qquad (\varepsilon\downarrow0)
\]

for every fixed Euclidean residual/tangent direction (v).  It derives this
from the strict derivative of the actual rank-selected inverse through
Mathlib's Fréchet rescaling lemma and explicitly reparameterises
(c=\varepsilon^{-1}).  This closes neither uniformity over a compact
tangent cell nor Jacobian/prior convergence; those remain the next genuine
two-variable analytic step.

The same module also proves the corresponding limit after the literal
forward map:

\[
 \varepsilon^{-1}\{F(\Xi(q_0+\varepsilon v))-F(\Xi(q_0))\}
 \longrightarrow DF(x)D\Xi(q_0)v.
\]

The equality (Xi(q_0)=x) is checked from the strict IFT construction,
not assumed.  Since subtracting the fixed target commutes with the displayed
difference, this is the real-residual linearisation needed later for the
Gaussian likelihood; it does not yet estimate it uniformly on a cell.

The fixed-noise COV integrability premise has also been repaired to match the
actual regularity budget.  Since the rank-selected coordinate already
contains one derivative of the C\(^{2}\) residual, its inverse is available
as a C\(^{1}\) map; C\(^{1}\), not C\(^{2}\), is sufficient for continuity of
the live determinant.  `integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_of_isCompact`
therefore now consumes precisely the existing pointwise C\(^{1}\) inverse
cell.  This removes an artificial regularity obstacle without freezing the
determinant or weakening the compact-cell COV identity.
`exists_compact_owned_euclideanLocalInverseCOVIntegrableCell` packages that
integrability with the very same derived owned cell, so later finite-noise
evidence calculations cannot accidentally combine a Jacobian bound from one
cell with an ownership or chart-validity certificate from another.

The identical local cell now supports numerator weights as well:
`integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_mul_continuousWeight_of_isCompact`
proves integrability of the live determinant times any continuous physical
weight pulled back through the actual inverse.  Consequently the future
bounded-Lipschitz proof must obtain global tails from the common `G_q`
budget, not by changing the COV cell or assuming a separate numerator
integrability hypothesis.

The remaining applications are analytic, not missing linear algebra:

1. apply the injective fixed-slice area formula on the already checked compact
   and injective cell, identifying \(\operatorname{normDet}T_q\) with the
   induced Hausdorff density under the project convention;
2. combine it with the honest ambient square COV formula on the same Euclidean
   chart cell, retaining the varying normal Gram field;
3. use the single closed-grid intrinsic \(G_q\) budget for normal exhaustion
   and countable physical-cell tails.

Simon, *Introduction to Geometric Measure Theory*, Chapter 2, §3,
Theorem 3.3 (and its injective consequence) supplies only item 1.  No
a.e.-level coarea formula is evaluated at the distinguished target fibre, and
no project-local area/coarea axiom may be added.

## Implementation consequence

The next N1 atom is the fixed-slice analytic application and its exact
Hausdorff-normalisation ledger, followed by N2's transport of the resulting
cell bound into the one intrinsic \(G_q\) budget.  It must retain pointwise
\(J_\tau\) and \(J_R\), and must not freeze either field, add a frame/reach
field, or add a second summable allocation.
