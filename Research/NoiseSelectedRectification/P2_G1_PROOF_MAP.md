# P2-G1 proof map: normal Gram volume without a direction error

## Status

This is the local proof map for P2-G1.  It records an orientation issue that
must be resolved before any existing P1 chart result is reused.  It proves no
general nonlinear coarea statement by itself.

### Closed calibration and remaining theorem

`P2NonperiodicSheetGeometry.lean` now closes all three local gates for the
literal nonperiodic residual

~~~
F(s,v)=(1+s^2)v.
~~~

For every fixed sheet coordinate `s`, it defines the actual inverse residual
chart `w -> w/(1+s^2)`, proves its Fréchet derivative and injectivity, derives
`J_s=1+s^2` from the direct normal derivative, and instantiates the square
change-of-variables formula with the coefficient `1/J_s`.  This is a useful
variable-normal-scale calibration: the chart, determinant, and integral all
refer to the same residual.  It is **not** the general P2-G1 theorem.  What
remains is a measurable chart construction and a quantitative uniformity
estimate on arbitrary Borel stratum cells of the proposed `C^2` class.

The calculation has also been extracted to
`P2PositiveProductNormalChart.lean`: for every literal positive product
residual `F(s,v)=a(s)v`, it proves the same fixed-`s` inverse-chart identity
from `a(s)>0`.  Thus the local volume computation is reusable across an
infinite family and is no longer a polynomial-specific algebraic accident.
This family still has an explicit global product splitting; it must not be
presented as the sought arbitrary embedded-stratum construction.

## The two coordinate maps are not interchangeable

Fix a stratum `S` of codimension `r`, a point `s in S`, and the injective
normal derivative

~~~
A_s = DF(s) restricted to N_s S,
J_s = sqrt(det(A_s^* A_s)).
~~~

There are two distinct maps near `s`.

1. **Ambient normal offsets.**

   ~~~
   Phi(s,v) = s + v,   v in N_s S.
   ~~~

   At `v=0`, an orthonormal tangent--normal frame makes `D Phi` an isometry.
   Its leading ambient volume factor is therefore `1`, not `J_s`.

2. **Residual coordinates.**  With `w = F(Phi(s,v))-y0`, the derivative in
   the normal variable is `D_v w = A_s`.  Thus the direct map

   ~~~
   (s,v) -> (s,w)
   ~~~

   has leading normal factor `J_s`, whereas its inverse residual chart

   ~~~
   (s,w) -> Phi(s,v(s,w))
   ~~~

   has leading factor `1/J_s`.

The posterior coefficient is `exp(-|s|^2/2)/J_s` precisely because the
likelihood is integrated in the `w` variables using the **inverse** residual
chart.  A proof that puts `J_s` directly into the final Hausdorff density has
the direction backwards.

## Exact local theorem sequence

For each physical tube from P2-G0, P2-G1 must establish the following in
order.

1. Construct a measurable orthonormal normal frame or an equivalent
   frame-free inverse-function chart on a Borel stratum cell.  Its source,
   image, and injectivity region must be named.
2. Prove the normal derivative of the direct residual-coordinate map is the
   actual restriction `A_s`, not a target projection chosen after the fact.
3. Apply the finite-dimensional square change-of-variables theorem to the
   *inverse* chart.  Derive its determinant as

   ~~~
   |det D Psi(s,0)| = tangentialDensity(s) / J_s,
   ~~~

   with `tangentialDensity(s)=1` in an orthonormal tangent--normal frame.
4. Prove a quantitative small-`w` version with a locally integrable remainder
   controlled by the P2-G0 `K/sigma` fields.  A pointwise determinant identity
   at `w=0` is not enough for rescaling.

The first two stages are geometric; the third is a square COV theorem; the
fourth is the analytic bridge needed by P2-G3.  None may be replaced by a
bare reference to the coarea formula.

## Blueprint-first execution rule

Before a Lean declaration is promoted, write a short human proof with the
same four numbered steps above and name the exact hypotheses used in each
step.  This is the ``lower-case blueprint'' workflow advocated in Terence
Tao's public Lean proof notes: first make the argument readable and check its
telescoping/dependency structure, then formalize small proof obligations whose
statements match that blueprint.  It prevents a local tactic success from
being mistaken for a global normal-bundle theorem.

For P2-G1 this gives three non-interchangeable gates:

1. **Geometry gate.**  From the literal `C²` residual and embedded stratum,
   construct a Borel source cell and an injective residual-coordinate chart.
   The normal frame or frame-free construction must be measurable; merely
   knowing the rank at each point is insufficient.
2. **Volume gate.**  Prove the derivative of the inverse chart on that named
   cell and identify its determinant with `tangentDensity / J_s`.  The
   existing `P2InverseResidualChartCoV.lean` may be used only after this
   identity is derived for the actual chart.
3. **Uniformity gate.**  Bound the small-residual determinant/prior variation
   by the `K/sigma` and usable-radius fields from P2-G0 on an integrable local
   envelope.  A formula only at `w = 0` has no dominated-convergence content.

The relevant external theory is used as a comparator, not as an untracked
black box: standard Bayesian Laplace results justify the local Gaussian
rescaling pattern, while the ordinary area/coarea formula identifies the
Jacobian convention.  Neither supplies the noncompact countable tail or the
variable-codimension allocation required by P2-G2/G3.  Any future appeal to
such a theorem must record its exact source and instantiate every
measurability, properness, and integrability hypothesis in this proof map.

## Reuse boundary

`P1RectangularNormalGram.lean` is reusable for the linear facts:

~~~
J_s^2 = det(A_s^* A_s),
J_s > 0 when A_s is injective.
~~~

`P1FiniteDimensionalTubeJacobian.lean` is reusable only after P2 supplies a
square, injective inverse residual chart on its actual source cell.

`P1LocalNormalChartCoV.lean` is **not** the P2 theorem: it assumes a full
output submersion and takes its determinant factorization as a hypothesis.
Its direct ambient-to-product chart carries a `J` factor; P2 needs the
inverse chart and hence the reciprocal coefficient.  The Phase-II proof must
not invoke that module as if it were a variable-rank normal-bundle/coarea
result.

`P2ProfileSheetDerivative.lean` is the first concrete calibration of this
boundary.  It computes the actual Fréchet derivative of the profile residual
on the sheet and obtains the vertical normal vector `(g(s),-1)`, whose
Euclidean Gram square is `1+g(s)^2`.  It validates the source of `J` in that
model, but intentionally does not turn this coordinate calculation into a
general inverse-chart or Hausdorff disintegration theorem.

The same module now computes the derivative at a literal isolated root:
it is diagonal in the two normal directions with entries `(g'(r),1)`, and is
surjective whenever `g'(r) != 0`.  It also proves that the profile's stored
finite-radius linear coercivity forces `g'(r) != 0` by a genuine
small-increment/derivative-limit contradiction.  This gives a closed local
mixed-rank calibration of the profile, while the general inverse-chart theorem
remains open.

`P2InverseResidualChartCoV.lean` now makes the orientation-safe square-COV
bridge explicit.  Given an actual inverse residual chart with a proved
determinant identity, its integral formula contains
`tangentDensity / normalGramFactor(normalMap)`.  It also proves positivity of
that reciprocal under injectivity of the direct normal derivative.  This does
not close P2-G1: the module deliberately requires the inverse chart,
measurable/injective source, and determinant identity as explicit inputs.

## General formal acceptance gate

Promote the **general** P2-G1 theorem only after a Lean module constructs the
required chart *from the arbitrary P2-G0 data*, rather than accepting it as an
interface field.  It must name measurable/injective source cells, calculate
the derivative, and derive the inverse-chart determinant from the rectangular
normal restriction, displaying `1/J_s` in the residual-coordinate integral.
A separate human proof must identify the theorem supplying the countable
Hausdorff assembly; that global step remains P2-G2/G3.  The nonperiodic
calibration above is evidence that this target has the correct orientation,
not a substitute for that construction.
