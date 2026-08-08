# O2 equal-dimensional fibre inclusion boundary

Status: **a trusted finite-dimensional transition theorem is formalized;
the generic embedded-clean-fibre derivation remains external.** This note
records both sides so that the adapter is not mistaken for a proof that a
pointwise tangent equality determines a fibre.

## What Lean now proves

`P1LocalEqualDimFibreTransition.lean` works with explicit parameter maps

\[
p,q:T\longrightarrow E
\]

and an explicit transition \(h:T\to T\). If \(Dh(t_0)\) is supplied as a
continuous linear equivalence and `HasStrictFDerivAt h Dh t0` is proved, then
Mathlib's finite/Banach inverse-function theorem gives an
`OpenPartialHomeomorph` with literal source \(U\) and target \(V\). The
module proves

\[
h(U)=V,\qquad p=q\circ h\text{ on }U
\quad\Longrightarrow\quad p(U)=q(V). \tag{1}
\]

Suppose, in addition, that a local geometry argument supplies

\[
D\cap F^{-1}(F(x))=p(U),\qquad
D\cap G_x^{-1}(G_x(x))=q(V), \tag{2}
\]

where \(G_x=P_{\operatorname{range}DF(x)}F\). Lean packages (1)--(2) as
`LocalCleanFullFibreData`, and consequently as the existing
`HasLocalProjectedFibreCompatibility`. This gives exact local equality of
the original and projected fibres; it is directly consumable by the
rank-selected product-tube and COV bridges.

The formal theorem is useful because it identifies the only genuinely
equal-dimensional step needed after a geometric proof has produced two local
parameter charts: prove the chart transition has an invertible derivative,
then use the trusted inverse-function theorem. No invariance-of-domain or
global injectivity is inserted as an assumption.

## Why this does not prove the generic clean-fibre claim

The intended external statement is the **constant-rank local normal-form
theorem**: a smooth map of constant rank is locally equivalent, in smooth
coordinates, to a coordinate projection. Applied to an embedded local full
level fibre with

\[
T_sS=\ker DF(s),\qquad \dim S=d-\operatorname{rank}DF(s),
\]

it produces the parameter charts and transition required in (2). A suitable
reference is Marco Gualtieri's *Topology I: Smooth Manifolds*, “Constant Rank
Theorem” course notes (the repository's existing bridge cites its Theorem
2.16 formulation): <https://www.math.toronto.edu/mgualt/courses/17-1300/>.
The conclusion needed here is local: an equal-dimensional immersed inclusion
of the two locally parametrized fibres is open around the selected point, so
the two image germs agree.

The pinned Mathlib API does **not** currently provide that deduction from
embedded-submanifold data:

* `Mathlib/Geometry/Manifold/SmoothEmbedding.lean` defines
  `Manifold.IsSmoothEmbedding` only as an immersion plus topological
  embedding. Its own TODO explicitly lacks the local-diffeomorphism to
  smooth-embedding route and contains no embedded-submanifold structure or
  same-dimension local-image theorem.
* `Mathlib/Geometry/Manifold/Submersion.lean` uses local normal forms as the
  *definition* of a submersion. Its TODO states that a finite-dimensional
  surjective `mfderiv` should imply submersion only after an inverse-function
  theorem bridge; therefore it cannot derive the required normal form from
  the rank condition used by P1.
* `Mathlib/Geometry/Manifold/Immersion.lean` supplies immersion charts, but
  no theorem turning an inclusion of same-dimensional embedded images plus
  tangent equality into equality of local image germs.

Accordingly, a future fully intrinsic Lean theorem must add either (a) a
finite-dimensional embedded-submanifold API with local charts and tangent
spaces, then prove the constant-rank/local-open inclusion lemma, or (b) a
verified Euclidean constant-rank normal-form theorem that exports the two
parametrizations in (2). Until then, callers must provide (2) explicitly;
using `P1LocalEqualDimFibreTransition` does not hide this obligation.
