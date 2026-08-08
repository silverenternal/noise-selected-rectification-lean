# O2 clean-stratum local geometry bridge

Status: **trusted Lean local normal-block theorem; external clean-fibre
incidence bridge remains.** No nonlinear coarea, Hausdorff-fibre formula,
disintegration, or global atlas follows from this document.

## What is now formalized

For a \(C^1\) residual \(F:E\to\mathbb R^m\) and selected point \(x\), set

\[
A=DF(x),\qquad P_A:\mathbb R^m\to\operatorname{range}A,\qquad
G_x(z)=P_A F(z),\qquad N=(\ker A)^\perp.
\]

`P1CleanStratumLocalGeometry.lean` constructs the orthogonal IFT chart of
the projected residual \(G_x\), which is a submersion at \(x\). It proves
the following exact local linear statements:

1. Its normal block on every \(n\in N\) is
   \[
   n\longmapsto (P_A(A n),0),
   \]
   where the second coordinate is the orthogonal tangent coordinate of
   \(G_x\). Thus the product chart does not use an arbitrary complement.
2. The first block is the codomain restriction of
   \(A|_N:N\to\mathbb R^m\) to \(\operatorname{range}A\), not a substitute
   matrix. Lean proves its `normalGramFactor` is exactly
   \[
   \sqrt{\det((A|_N)^*(A|_N))}.
   \]
3. The active, Borel Gram--Schmidt normal-frame vectors already constructed
   in `P1GeneralBorelOrthonormalNormalFrame.lean` enter this same normal
   block pointwise. This is a measurable-frame connection, not a claim that
   those fields form a smooth tubular frame.
4. An original-fibre chart is available only under the explicit
   `ProjectedFibreCompatibilityOn` predicate. Its theorem is an iff on the
   actual chart source, not an unstated clean-fibre inference.

`P1CleanStratumBorelPivotAtlas.lean` strengthens the measurable part without
crossing the smooth-tube boundary.  It defines the active finite
Gram--Schmidt pivot set, proves that every fixed pivot pattern is a Borel
cell, and proves that these finitely many cells form a pairwise-disjoint
Borel partition of the Euclidean source.  On the cell for a pattern `I`, the
fixed subtype `{i : Fin m // i in I}` gives an orthonormal frame spanning the
actual normal space.  Thus a rank-`r` clean stratum may be cut into finitely
many Borel pieces with a fixed measurable frame index type; Lean also proves
that this type has exactly the intrinsic normal-space dimension, hence `r`
on a rank-`r` stratum. This removes the otherwise hidden variable-index issue
in the phrase “measurable normal frame”; it does **not** make that frame
differentiable.

The linear coefficient is therefore settled before any nonlinear
change-of-variables argument: the projection to the actual derivative range
does not turn the rank-\(r\) Gram factor into the invalid full-output
\(\sqrt{\det(AA^*)}\), which vanishes when \(r<m\).

## New trusted local recognition route

`P1CleanStratumLocalRecognition.lean` adds two non-vacuous, local results
that are deliberately narrower than the still-missing general clean-fibre
theorem.

First, it proves that the actual normal derivative

\[
 DF(x)|_{(\ker DF(x))^\perp}:(\ker DF(x))^\perp\longrightarrow
 \operatorname{range}DF(x)
\]

is a `ContinuousLinearEquiv` after the codomain restriction.  The proof
orthogonally decomposes any preimage into its kernel and normal parts, so the
surjectivity is not hidden in a dimension-counting coordinate choice.  Lean
then identifies the `normalGramFactor` of this literal equivalence with
\(\sqrt{\det((DF|_N)^*DF|_N)}\).  This closes the *base-point normal linear
Jacobian* needed by (T3); it does not assert a nonlinear tube Jacobian away
from the base point.

The same file also builds the entire rank-selected product derivative as a
`ContinuousLinearEquiv`
\[
 E\simeq \operatorname{range}DF(x)\times\ker D(P_xF)(x),
\]
with the inverse constructed from that literal normal equivalence plus the
actual tangent vector.  The subsequent inverse-tube module identifies the
corresponding IFT inverse with this existing chart inverse as a germ, so the
chart inverse is `C¹` at its base point and has the certified inverse
derivative.  This is a local statement only: it says nothing about a Jacobian
bound on a whole tube.

Second, it formalizes a directly checkable special local hypothesis

\[
 F(z)-F(x)\in\operatorname{range}DF(x) \qquad(z\in U).\tag{ARC}
\]

Called `FrozenRangeResidualClosureOn`, (ARC) makes the frozen projection
faithful on residual differences, hence Lean proves
`ProjectedFibreCompatibilityOn` and shrinks the actual rank-selected IFT
source to a single neighbourhood that recognizes the original fibre at every
point.  An explicit affine factorization
\(F(z)=F(x)+r(z)\), with
\(r(z)\in\operatorname{range}DF(x)\), is also proved to imply (ARC).
This route applies, for example, to a residual whose local output is confined
to a fixed affine rank-\(r\) output plane.  It is **not** claimed for a
general clean fibre, whose derivative range can rotate along the stratum.

Thus this module supplies an exact formal test case for local original-fibre
recognition.  It must not be substituted for the general clean-fibre bridge
in the P1 theorem.

`P1CleanFullFibreParametrization.lean` supplies a second, chart-level route
that is useful once a geometric proof has been carried out outside the
current Mathlib boundary.  Its `LocalCleanFullFibreData` record carries one
neighbourhood and one explicit parametrization, together with the two exact
equalities

\[
U\cap F^{-1}(F(x))=\phi(V),\qquad
U\cap G_x^{-1}(G_x(x))=\phi(V).
\]

Lean derives `ProjectedFibreCompatibilityOn`, then the existing
rank-selected IFT original-fibre recognition, from these concrete image
equalities.  This is intentionally an adapter: it does not infer either
equality from a word such as “clean”, nor does it claim a constant-rank,
embedded-submanifold, or coarea theorem.

`P1RankSelectedInverseTubeDifferential.lean` now closes the remaining
*base-point differentiability* gap for that local product chart.  It names the
literal rank-selected coordinate map, proves it agrees pointwise with the
existing IFT chart, identifies the strict-IFT inverse germ with the chart
inverse, proves the latter is `C¹` at the base coordinate, and proves its
strict derivative is

\[
  \bigl(D( P_xF,\operatorname{proj}_{\ker D(P_xF)})\bigr)^{-1}.
\]

In particular, for every intrinsic normal vector \(n\), this inverse
derivative maps \((DF(x)|_N n,0)\) back to \(n\).  This is an actual
derivative statement about the local product parametrization, rather than a
topological inverse plus an asserted Jacobian.  It still does **not** provide
a smooth normal frame on a stratum, a uniform tube radius, or a nonlinear
Hausdorff-coarea formula; those are exactly the next geometric ingredients.

`P1RankSelectedProductChartRegularity.lean` carries this one step into the
forward COV chain without changing the geometry claim.  It proves that the
literal rank-selected coordinate is globally `C¹`, gives its pointwise
Fréchet derivative (true projected-residual derivative plus the frozen
orthogonal tangent block), and proves the ambientized square chart has a
nonzero Jacobian on an explicit positive-radius coordinate ball at the
selected point; on a possibly smaller ball it obtains a strictly positive
lower bound on its absolute square determinant.  Consequently
its square COV theorem now consumes the canonical `fderiv` rather than a
caller-supplied differentiability field.  The determinant's normal/tangent
factorization remains deliberately open: nonzero square determinant is not a
Hausdorff coarea identity and cannot be advertised as one.

For the narrower `FrozenRangeResidualClosureOn` class, the same module now
intersects the derived Jacobian ball with the independently proved
original-fibre recognition neighbourhood.  The resulting one positive-radius
cell is in the real chart source, has nonzero ambientized determinant, and
has the correct original-fibre zero slice.  This is a useful fully certified
local COV cell, but its explicit frozen-range premise is essential and is not
a replacement for the arbitrary clean-fibre theorem.

More generally, the same cell theorem consumes
`LocalCleanFullFibreData`: two actual local parametrized-image equalities for
the original and projected fibres.  It then yields a positive radius, a
strictly positive square-Jacobian lower bound, and the original-fibre slice
on one real chart domain.  This eliminates a downstream interface gap once a
clean-fibre proof has supplied its genuine local geometry.  It deliberately
does not pretend that the adapter derives those two image equalities from
bare clean embedded-fibre assumptions.

There is also a higher-regularity local result.  If the residual is `C²`, the
ambientized coordinate is `C²` and Lean constructs a `C¹` field of continuous
linear equivalences that agrees locally with its actual `fderiv`, together
with a `C¹` field of inverse linear maps.  This is the missing *local inverse
Jacobian-field* interface for quantitative tube work; it is still only a germ
near one point and says nothing about a global smooth normal frame or a
uniform tube along a noncompact stratum.

`P1LocalEqualDimFibreTransition.lean` now formalizes the finite-dimensional
image-germ step after those parametrizations have been produced. If two
parameter maps are related on a source neighbourhood by an explicit
transition with an invertible strict derivative, Lean obtains its actual IFT
source and target and proves the two images agree there. Given the two
fibre-image facts on those parameter sets, it constructs
`LocalCleanFullFibreData` and the named projected-fibre compatibility.
This removes no geometric hypothesis: the constant-rank/embedded-fibre proof
still has to construct the parameter maps, their transition, and both
fibre-image equalities. The exact Mathlib gap is recorded in
`O2EqualDimFibreInclusionBoundary.md`.

`P1KernelTangentFibreRecognition.lean` removes two stronger-looking but
unnecessary inputs from that transition route.  At its innermost level,
suppose a real local fibre branch is written in the tangent parameter type of
the rank-selected chart, passes through the base point, remains in the
original fibre on an open parameter neighbourhood, and has the stated strict
base derivative equal to the tangent subtype inclusion.  Lean proves that
the induced orthogonal tangent-coordinate transition has derivative exactly
the identity.  After restricting the strict-IFT source to parameters whose
ambient image lies in the real chart source, its IFT target is open.  Every
nearby projected-fibre point with tangent coordinate in that target is then
identified, by rank-selected-chart injectivity, with a point of the genuine
fibre parametrization.  Thus it derives
`HasLocalProjectedFibreCompatibility` without a separately supplied
projected-fibre image equality.

The file now also removes the artificial requirement that an embedded chart
already use that kernel subtype.  An abstract finite-dimensional chart space
is transported through a supplied continuous linear equivalence to the
kernel; more importantly, `StrictOriginalFibreChartAt` *derives* this
equivalence from the chart derivative, assuming only that the derivative is
injective and its literal range is the selected tangent kernel.  The proof
corestricts the derivative to the kernel, proves bijectivity directly, and
then applies the chain rule.  This is the exact differential conclusion that
a standard clean embedded-fibre chart is expected to supply.

`StrictOriginalFibreChartAtOriginalKernel` removes the last rank-selector
artifact from that entry point.  Its range condition is the ordinary

\[
  \operatorname{range}D\phi(0)=\ker DF(x),
\]

and Lean transports it through the already-proved equality
\(\ker D(P_xF)(x)=\ker DF(x)\).  Thus a classical clean-fibre chart can be
plugged into the local recognition theorem in its usual tangent-space
language; no caller has to guess which projected residual type appears
downstream.

This is a real reduction in the clean-fibre bridge, but not a replacement for
embedded-submanifold geometry: the remaining external step is now to obtain
a local fibre-valued chart with that derivative/range property from a general
clean embedded fibre (and subsequently to construct smooth normal tubes and
coarea).  The same theorem is connected directly to the certified COV chain:
it exports an original-fibre `C¹` square-COV cell with a positive ambient
radius and a strictly positive lower bound for the canonical chart determinant.
Thus an actual clean chart can now pass through fibre recognition and local
COV without fabricating a second projected-fibre parametrization or manually
normalizing its parameter coordinates.

## The one external local theorem still needed

Let \(c=F(x)\), \(r=\operatorname{rank}DF(x)\). A usable clean-fibre
hypothesis is that, in an ambient neighbourhood of \(x\),
\(S=F^{-1}(c)\) is an embedded \(C^1\) submanifold of dimension \(d-r\) and

\[
T_zS=\ker DF(z)\quad(z\in S).\tag{CF}
\]

Then the projected level set \(G_x^{-1}(G_x(x))\) is, by the submersion IFT,
an embedded \(d-r\) submanifold near \(x\). Since \(S\) is included in that
level set and their tangent spaces agree at \(x\), the equal-dimensional
inclusion is locally open by the manifold inverse-function theorem. After
shrinking the ambient neighbourhood this is exactly
`ProjectedFibreCompatibilityOn`.

This deduction is a standard differential-topology consequence of the
constant-rank/regular-level-set normal form; see Theorem 2.16 in
[Gualtieri, *Topology I: Smooth Manifolds*](https://www.math.toronto.edu/mgualt/courses/18-1300/docs/18-1300-notes.pdf).
The pinned Mathlib tree supplies the finite-dimensional strict IFT used above
but not a formal constant-rank theorem nor the embedded-submanifold
equal-dimension local-open lemma. Hence `(CF) ⇒ ProjectedFibreCompatibilityOn`
is **not** claimed as a Lean theorem here.

## External dependency table and the next narrow formal target

The remaining work is split at theorem granularity.  Each row lists an
external statement that must be cited in a submission, the exact established
Lean boundary, and the narrowest subsequent lemma worth formalizing; none is
being smuggled in through a typeclass or a `Prop` named "clean".

| Required statement | Source / hypotheses to carry | Present trusted boundary | Next Lean target |
| --- | --- | --- | --- |
| Clean embedded fibre gives local equality with the frozen projected level set | Constant-rank/regular-level-set normal form; (S=F^{-1}(c)) must be an embedded (C^1) **local full fibre**, (dim S=d-r), and (T_sS=\ker DF(s)) on its cell. Gualtieri, Theorem 2.16, supplies the local normal form. | `P1CleanFullFibreParametrization` now proves that two supplied chart-level parametrized-image equalities yield `HasLocalProjectedFibreCompatibility` and IFT recognition; `P1CleanStratumLocalRecognition` separately proves the affine frozen-range case. | Formalize, or import, the differential-topology derivation of those two image equalities from the clean embedded-fibre hypotheses.  The adapter must not be mistaken for that derivation. |
| Smooth normal tube and base-point tube Jacobian | Tubular-neighbourhood theorem on a relatively compact (C^2) embedded cell; smooth orthonormal normal frame, injective tube after radius shrink. | `P1RankSelectedInverseTubeDifferential` proves that the actual local product-chart inverse is `C¹` at its base, with its exact strict inverse derivative and normal inverse-block identity. `P1RankSelectedProductChartRegularity` proves the corresponding forward square chart is `C¹`, has its real `fderiv`, and has a positive-radius source ball with a strictly positive square-Jacobian lower bound. The Borel pivot frame is still only measurable. | Supply a smooth normal frame/tube on an embedded cell and identify its derivative with this certified local product derivative; retain tube existence as external until Mathlib has the needed submanifold API. |
| Nonlinear Hausdorff coarea/disintegration | Euclidean coarea for locally Lipschitz defining map, including measurable fibre kernel; Federer §3.2.22 / Simon Ch. 2 §7. | `P1LocalNormalChartCoV` proves only square ambient COV under an explicit determinant factorization. | Use the supplied local tube data to prove the *ordinary square-coordinate* integrand rewrite; do not state fibre-Hausdorff disintegration in Lean until the nonlinear coarea theorem is imported/formalized. |
| Countable physical allocation / trace | Second countability plus an explicitly constructed locally finite chart/tube allocation; trace must sum to one on each stratum and control cross-stratum incidence. | Borel pivot partitions, countable full-rank chart extraction, and trace reassembly are separately trusted. | Formalize the adapter from explicitly disjoint allocated tube images to the existing `BaseTracePartition`; no summable envelope may be introduced as an input. |

This table narrows the general O2 obstruction: it is no longer a missing
normal coefficient or an unspecified local chart.  It is the genuine
manifold/tube/coarea bridge from an arbitrary nonlinear clean fibre to the
already certified local normal equivalence and countable law machinery.

## What remains separate after this bridge

Even once the clean-fibre incidence theorem is formalized, O2 still requires
a differentiable tubular normal frame/chart with a Jacobian estimate,
countable compatible chart allocation, geometric noncompact integrability,
and a nonlinear Hausdorff-fibre/coarea-disintegration theorem. The Borel
normal frame and the local coefficient above do not supply any of them.

In particular, a proof must use a separately chosen smooth local normal frame
on each relatively compact manifold chart to define its tube map.  The Borel
pivot frame is admissible for measurable chart allocation and for measurable
coefficient fields only; differentiating it would be an invalid change of
regularity and is prohibited by the O2 proof boundary.
