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

The already instantiated injective fixed-slice area formula yields

\[
 \int_C \phi(\tau(u))\rho(\tau(u))\frac{J_\tau(u)}{J_F(u)}du
 =\int_{\tau(C)}\phi(z)\rho(z)J_F(z)^{-1}
 \,d\mathcal H^{\dim C}(z). \tag{C7'}
\]

So the local limiting coefficient is precisely \(d\mathcal H/J_F\), with
no chart-centre freezing.

## Checked and external boundary

Lean checks the inverse chart, literal ownership, compact slice cell, slice
metric Jacobian, normal Gram fields, normal/tangent base block, and owned-ball
tangent equality (C1). The remaining generic Lean rendering of (C3)--(C5) is
a pointwise `WithLp` exterior-volume lemma, not a probabilistic assumption.

`P2NSRSEuclideanInverseDifferential` now closes the prerequisite that was
previously only implicit in this paragraph.  On one literal-owned Euclidean
ball it proves, at every coordinate point (q),


\[
 D\Psi_x(\Xi_x(q))\,D\Xi_x(q)=I.
\]

It now also proves the reverse ambient relation

\[
 D\Xi_x(q)\,D\Psi_x(\Xi_x(q))=I.
\]

The proof differentiates both actual local identities, after proving that the
strict Euclidean inverse agrees as a germ with the literal IFT inverse and
remains in the chart source/target pair.  Thus (C6)'s derivative identities
may now be derived from an actual pointwise local diffeomorphism; they are not
a base-point IFT extrapolation.  The still-open step is the
finite-dimensional exterior-volume decomposition that converts these block
identities into (C3)--(C5).

The corresponding non-base derivative of \(\Psi_x\) is also now explicit in
Lean: after the declared `WithLp 2` transport it is
\((D R_x(\Xi_x(q)),K_x)\), where the first block is the **live** derivative
of the frozen projected residual and \(K_x\) is the fixed orthogonal-kernel
coordinate.  This records exactly where the normal block can vary and rules
out a hidden replacement of \(D R_x(\Xi_x(q))\) by its value at the base.

Consequently C6 itself is now machine-checked in the declared product order.
If `inl` inserts a residual/normal coordinate and `inr` inserts a
tangent coordinate, Lean proves

\[
 DR_x(\Xi_x(q))D\Xi_x(q)\,\mathrm{inl}=I,
 \qquad
 DR_x(\Xi_x(q))D\Xi_x(q)\,\mathrm{inr}=0.
\]

This is precisely \(DR\,B_u=I\) and \(DR\,A_u=0\) in the notation above.
Only the subsequent exterior-volume calculation, not the differential block
identity, remains open.

The algebraic half of C7 is now also formalized.  The existing Gram operator
\(B^*(BB^*)^{-1}B\) is proved to be the live normal orthogonal projection at
a same-point submersion.  Applying it to the C6 normal right inverse produces
another right inverse of \(DR\), with no frame choice.  What remains is the
nontrivial combination with the tangential exterior volume.  More precisely,
the projected map is now lifted into the canonical normal subtype, and Lean
proves its rectangular Gram factor is exactly
\[
 \operatorname{normDet}(B_{\rm normal}^{-1})=J_R^{-1}.
\]
The positivity needed to divide is derived from the canonical normal
restriction itself.  Thus the residual-side normal-volume factor in C3/C4 is
closed; the remaining step is to factor the full ambient inverse volume into
this normal factor and the fixed-slice tangential factor.

There is now no ambiguity between that projected construction and the
intrinsic inverse.  The new checked theorem
`frozenResidualNormalRightInverse_eq_canonicalNormalRestrictionEquiv_symm`
identifies the Gram-projected, normal-valued C6 right inverse *exactly* with
the inverse of the true restriction
\(DR|_{N_u}:N_u\to\operatorname{range}DR\).  Hence the reciprocal factor is
not attached to an auxiliary pseudoinverse: it is the metric determinant of
the canonical normal inverse.  The sole open algebraic step remains the
orthogonal exterior-volume factorisation for its direct sum with the actual
tangent derivative.

This identification is also instantiated at an arbitrary point of the
strict Euclidean inverse chart.  In particular,
`fderiv_projected_normalInverse_eq_intrinsic_normalInverse` starts with the
literal C6 normal block \(D\Xi(q)\,\mathrm{inl}\), derives submersivity from
its checked right-inverse relation, and concludes that its Gram projection is
the inverse of the **live** canonical residual normal restriction.  Thus the
remaining direct-sum factorisation is attached to the actual chart field,
not merely to a standalone finite-dimensional template.

The required tangential completeness is now checked at the same live chart
point.  `range_fderiv_localInverse_tangentBlock_eq_frozenResidual_ker` proves
\[
 \operatorname{range}(D\Xi(q)\,\mathrm{inr})=\ker DR_x(\Xi(q)).
\]
Its reverse inclusion is constructive: a vector in the residual kernel is
first mapped by the derivative of the coordinate, whose first `WithLp 2`
block vanishes by the exact live derivative formula; the inverse differential
then sends that pure tangent coordinate back to the original vector.  This
removes the last unproved range assertion needed to replace the combined
normal/tangent columns by an orthogonal direct sum in C3.

The same argument now promotes the tangent block to the checked continuous
linear equivalence `fderivLocalInverseTangentEquiv` from the fixed tangent
coordinate to the live \(\ker DR\).  Its injectivity is obtained by applying
the coordinate derivative to a presumed tangent collision; its surjectivity
is the preceding range equality.  Therefore the tangent factor has a genuine
metric determinant at every qualified chart point, rather than a formal
``rank equals dimension'' placeholder.
Its companion `fderivLocalInverseTangentEquiv_apply_coe` preserves the exact
ambient representative \(D\Xi(q)\,\mathrm{inr}\), so subsequent product
determinant calculations may use the equivalence without replacing the
nonlinear chart derivative by an abstract isomorphism.

The algebraic shear step has now been isolated and kernel-checked in
`P2NSRSEuclideanProductShear`.  For every finite-dimensional map
\(S:A\to K\), it defines the genuine `WithLp 2` shear
\[
 (a,k)\longmapsto(a,Sa+k)
\]
by explicit coordinate conjugacy and proves, via a lower block-matrix
determinant calculation, that its determinant and metric Jacobian are one.
This supplies the exact invariant-volume operation needed to remove the
tangent component of the unprojected C6 normal block.  The remaining C3 work
is now to construct the particular live shear from that component and prove
the resulting factorisation of \(D\Xi(q)\).

`P2NSRSResidualNormalTangentAssembly` now also supplies the other generic
C3 atom: for any live residual derivative \(B\), its canonical normal space
\((\ker B)^\perp\) and kernel \(\ker B\) are assembled by literal ambient
addition in `WithLp 2`, with unit metric Jacobian.  Thus neither the shear
nor the normal/kernel orthogonal assembly carries an untracked volume term.

The source of the remaining shear is likewise formalized.  The generic
`continuousLinearMap_eq_projectedNormal_tangent_remainder` splits any
Euclidean product derivative into projected normal, tangent, and normal-input
remainder blocks.  The companion
`comp_rightInverse_sub_projectedRightInverse_eq_zero` proves that for the
actual Gram-projected C6 right inverse, this remainder is killed by the live
residual derivative.  It therefore has a canonical codomain in the checked
tangent kernel; no off-diagonal component is being assumed away.

This is now carried through to the exact shear parameter.  The checked map
`rightInverseTangentRemainder` has codomain `ker B`, and, for the actual
tangent equivalence (T:K\simeq\ker B),
`rightInverseShearParameter` is precisely

\[
  S=T^{-1}\bigl(L-P_NL\bigr):R\longrightarrow K.
\]

The theorem `rightInverse_eq_normalInverse_add_tangentShear` proves the
literal identity

\[
  Lr=N_R^{-1}r+T(Sr).
\]

Thus the off-diagonal entry is now a concrete, live-derived map.  The
composition equality is also closed: `inverseDerivative_eq_normalTangentShear`
proves that any C6 inverse derivative factors as

\[
 D\Xi=\mathcal A_B\circ(N_B^{-1}\times T)\circ\operatorname{Shear}_{S},
\]

and `fderiv_localInverse_eq_normalTangentShear` instantiates it on every
qualified point of the actual strict NSR-S Euclidean inverse chart.  Here
\(\mathcal A_B:(\ker B)^\perp\times\ker B\to E\) is the literal orthogonal
assembly.  Both \(\mathcal A_B\) and \(\operatorname{Shear}_{S}\) already
have checked unit metric Jacobian.  No selection of a complement, frame, or
auxiliary atlas remains in this step.

The metric-volume calculation is now closed as well.  The source and target
of \(N_B^{-1}\times T\) are first closed by explicit standard-orthonormal-
basis isometries, each with checked unit metric Jacobian.  The resulting
`WithLp 2` endomorphism is conjugate to a raw block product, so its determinant
is the product of the two closed block determinants.  Lean then obtains

\[
 \operatorname{normDet}D\Xi(q)
 =J_R(q)^{-1}\,\operatorname{normDet}T_q.
\]

This is `normDet_fderiv_localInverse_eq_inv_normalGram_mul_tangent`.  The
remaining work is therefore analytic rather than linear-algebraic: the
injective fixed-slice area formula identifies the tangential factor with
Hausdorff density, and the N2 budget must dominate the noncompact assembly.

The following remain explicit external analytic applications:

1. C\(^1\) ambient change of variables on the compact inverse product cell;
2. Simon, Chapter 2, Theorem 3.3, for the injective fixed-slice area formula;
3. dominated convergence and normal exhaustion under the single N2 \(G_q\)
   budget.

This does not evaluate an a.e.-level coarea formula at the distinguished
target fibre.

## Implementation consequence

The next Lean atom is the actual inverse-chart version of (C3)--(C5), keeping
pointwise \(J_\tau\), \(J_R\), and \(J_F\). It must not freeze any of them,
add a frame/reach field, or add a second summable allocation.
