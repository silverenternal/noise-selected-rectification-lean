# O2 Hausdorff-normalized normal-chart boundary

Status: **Lean-certified affine planar normalization and a generic framed-tube differential/IFT germ; not a nonlinear coarea theorem.**

`P1PlanarHausdorffNormalizedTube.lean` audits the normalization that is easy
to lose in a square-chart calculation.  For the explicit tube

\[
  \Phi_\theta(s,v)=s(\cos\theta,\sin\theta)
      +v(-\sin\theta,\cos\theta),
\]

the base coordinate is arc length and the normal coordinate is signed
Euclidean distance.  Lean proves that the two frame vectors are unit and
orthogonal, that the residual is exactly `v`, that its actual Frechet
derivative on the unit normal has scale one, and that

\[
  |\det D\Phi_\theta(s,0)|=1.
\]

It then instantiates the existing local square-chart COV interface, giving
an unweighted coordinate integral on every measurable tube.  Hence this
special case has the intended `pi / J` normal coefficient: there is no
additional unproved `jPhi(s,0)` factor.

`P1FramedNormalTube.lean` now performs the first genuinely generic portion of
that next step. Given an actual base parametrization `b(u)` and an actual
differentiable frame `N(u) : normal -> ambient`, it defines

\[
  \Phi(u,v)=b(u)+N(u)v
\]

and Lean proves directly by the Fréchet product rule that, at `(u,0)`,

\[
  D\Phi(u,0)[\dot u,\dot v]=Db(u)[\dot u]+N(u)[\dot v].
\]

The derivative of the varying frame is not discarded: its contribution is
proved to be applied to the literal zero normal vector. When a separately
proved continuous-linear equivalence equals this derivative, the module
constructs the strict-IFT local inverse and proves its exact base value and
eventual left-inverse germ. Thus an application must provide an actual
invertibility/determinant certificate; a dimension count or Borel frame
cannot silently become a tube.

The planar normal side is now stronger than mere measurability:
`P1PlanarScalarNormalFrame.contDiff_planeNormalFrame` derives a `C¹` canonical
unit normal frame from a globally noncritical `C²` scalar planar residual. It
first proves that the derivative/Riesz gradient is `C¹`, then proves that the
nonzero normalisation is `C¹`; no smoothness is asserted at a critical point.
This can supply the `N` input of the framed-tube lemma directly from `F` in
that planar codimension-one subcase.

`P1PlanarFibreGermFromResidual.lean` removes the remaining **local base
input** in that same subcase.  At a noncritical point it forms the literal
product coordinate

\[
  z\longmapsto\bigl(F(z),\,P_{\ker DF(x)}(z-x)\bigr),
\]

proves directly that its derivative is a continuous linear equivalence, and
restricts its strict-IFT inverse to the exact `F=F(x)` slice.  Lean proves
that this fibre germ has an open parameter domain containing zero, maps into
the **original** level fibre, returns `x` at zero, and has derivative equal
to inclusion of `ker DF(x)`.  Thus the local tangent-normal compatibility is
derived from the residual rather than supplied as a separate base chart.  It
is only a local scalar-planar result: it does not produce a global connected
component parametrisation, arc-length coordinate, noncompact tube radius,
Hausdorff-normalized volume formula, or any general rank-deficient
clean-fibre/coarea theorem.

The same module now closes the corresponding **basepoint local-tube**
calculation rather than leaving a separate framed-base placeholder. For a
`C²` scalar residual and one noncritical point it proves that the very
strict-IFT fibre inverse above is `C²` at its target. It then builds the
normal line from the canonical Riesz normal evaluated along that inverse,
proves that line is `C¹` at the fibre origin using only the positive normal
scale at the selected point, and forms the actual map

\[
 (t,r)\longmapsto \operatorname{germ}(t)+rN(\operatorname{germ}(t)).
\]

Lean derives its tangent column, normal orthogonality, normal-scale
coordinate change, and strict-IFT derivative equivalence from `DF`; no base,
frame, or equivalence is received as an independent hypothesis. Its local
partial homeomorphism contains `(0,0)` and has the standard eventual
left-inverse germ. This closes only the planar scalar **local** tube
placeholder. It provides neither a quantitative/uniform radius, a global
embedded component or arc-length parametrisation, a Euclidean
Hausdorff-density normalization, a determinant-one formula, nonlinear
coarea/disintegration, nor a countable physical allocation. Those remain
material O2 obligations.

`P1PlanarLevelSetFramedTube.lean` additionally removes a second possible
disconnect in that subcase. Given a genuine differentiable base `b` satisfying
the original level-set identity `F(b(s)) = y`, it differentiates that identity
and proves `DF(b(s)) b'(s)=0`; the Riesz-adjoint identity then proves that
`b'(s)` is orthogonal to the canonical normal. Consequently a separately
certified unit-speed base and the derived unit normal have the exact
orthonormal-column compatibility required by a local Hausdorff tube. The file
stops before a determinant claim because the parameter product norm must not
be confused with the Euclidean/Hausdorff coordinate metric.

The same file now derives the framed-tube **invertibility** certificate in
that subcase. It forms the literal two-column map
`(a,b) ↦ a b'(s) + b N(b(s))`, proves injectivity by taking its inner product
with each unit orthogonal column, upgrades it to a continuous linear
equivalence using the explicit two-dimensional finrank equality, and proves
that it is exactly the strict derivative of the actual
`b(s)+v N(b(s))` tube. Thus the strict-IFT input is no longer a freely
provided equivalence for a unit-speed noncritical planar level base. This
still establishes only a germ; it does not assert an injectivity radius,
global tube, determinant-one COV, or Hausdorff/coarea formula.

`P1PlanarLevelSetLocalCoV.lean` makes the resulting germ operational without
overreading it.  After an explicit linear identification between the ambient
plane and the `(s,v)` product coordinates, it forms the strict-IFT partial
homeomorphism and proves the ordinary finite-dimensional COV identity on
every **measurable cell whose image lies in that actual IFT source**:

\[
  \int_{\Phi(C)} g(x)\,dx
  = \int_C |\det D\Phi(z)|\,g(\Phi(z))\,dz.
\]

The literal determinant is retained, and the source-membership hypothesis is
not replaced by a guessed radius.  This provides a usable local cell for a
future atlas construction, but still does not establish a uniform tube,
determinant-one/Hausdorff normalization, nonlinear coarea disintegration, or
any noncompact countable-atlas allocation.

The same module also applies Lindelöf extraction to the **actual** strict-IFT
sources along a supplied global unit-speed level base.  It returns a
countable family whose zero-section parameter domains cover the entire real
parameter line.  This removes neither self-intersections of the ambient base
image nor overlap allocation between tube images, and it supplies no
Gaussian-weighted tail bound.  It only establishes the honest topological
input that a later noncompact atlas proof is allowed to use.

The remaining boundary is still material. The development does not yet derive
a differentiable embedded base parametrization, an arc-length/Hausdorff base
density, or a determinant-one certificate for the generic framed tube.
Likewise, `P1FiniteNormalTube` intentionally retains the literal square-chart
determinant and does not declare it to be a Hausdorff factor. A nonlinear
area/coarea disintegration bridge is still required before a general
clean-fibre formula can replace the chart factor by intrinsic Hausdorff
measure and `sqrt(det(A* A))`.
