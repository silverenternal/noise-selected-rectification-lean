# N2 intrinsic-budget bridge

## Exact node

For the literal NSR-S decomposition `stratum : iota -> Set R^d`, define

\[
 M_\alpha(F,q)=\int_{S_\alpha}
   G_q^{\mathrm{closed}}(F;s)\,d\mathcal H^{d_\alpha}(s),
 \qquad
 G_q^{\mathrm{closed}}=
 \frac{e^{-\lVert s\rVert^2/2}}{J(s)}
 \left[1+u(s)^{-q}+
 \left(\frac{K(s)+1}{\sigma(s)}\right)^q+
 \left(\frac{K(s)+1}{\sigma(s)^2}\right)^q\right].
\]

Here `u`, `K`, and `sigma` are the least closed-grid radius, remainder, and
finite-pivot Cramer scale already derived from the literal `C²` forward map;
`J` is its derived normal Gram factor.  The condition is

\[
  \sum_\alpha M_\alpha(F,q)<\infty.
\]

`P2NSRSIntrinsicGqBudget.lean` makes this exact quantity a Lean proposition
over literal Hausdorff stratum measures.  It proves only the valid consequence
that the `toNNReal` stratum masses are summable.  It does **not** claim that
`C²` alone proves the budget.

The same file also proves invariance under every bijective reindexing of the
literal strata.  This closes a basic but important blueprint check: the global
condition is a property of the geometric decomposition, not of a convenient
natural-number coding chosen later for a physical allocation.

## Why the condition is necessary to state

The classical coarea formula identifies the normal Jacobian as the factor
relating ambient and level-set integrals, but it does not turn arbitrary
noncompact `C²` fibres into finite Gaussian inverse-Jacobian mass.  The
existing escaping witness is the project-side falsification test: local
regularity can hold while global posterior mass escapes.  Thus replacing this
condition by an undeclared chartwise `Summable` sequence would hide precisely
the global hypothesis that the theorem needs.

## Dependencies and next proof edges

1. **Closed now:** the pointwise field is Borel and the one budget yields a
   summable sequence of literal stratum masses.  The finite-head consequence
   is now explicit as well:
   `exists_finset_closedGridIntrinsicGqStratumMass_tail_lt` chooses, for every
   positive real tolerance, a finite set of literal stratum labels whose
   disjoint finite remainder has smaller total mass.  This is derived solely
   from the one budget and is invariant of any allocation enumeration.  Its
   countable-complement strengthening
   `exists_finset_closedGridIntrinsicGqStratumMass_tsum_compl_lt` controls the
   entire `tsum` outside the head.  Neither result yet bounds physical cells:
   that transfer is exactly what the N1 fixed-level area/coarea bridge must
   supply.
2. **N1/A3 (open):** prove, or externally cite in the human theorem, the
   compact injective nonlinear area/coarea identity in the project
   Euclidean-Hausdorff normalization.  Current Lean has only square COV and
   two-sided bi-Lipschitz Hausdorff bounds.
3. **N1/A4 (open):** transfer the field through a named normal product cell,
   with distortion bounded by this same `G_q`.
4. **N2 (open):** use the resulting local bound to inject allocated physical
   cells into `M_alpha`; then P1's existing one-integral tail machinery yields
   the shared numerator/denominator tail.
5. **Positive-instance gate:** prove the periodic mixed witness satisfies the
   budget from its literal bounded geometry and Gaussian packing.  Do not
   promote the generic theorem before this gate closes.

### First positive-instance reduction now closed

`P2NSRSClosedGridTaylor` now proves that any explicit closed-grid certificate
at a point bounds the **canonical least** certificate from above, hence bounds
the live remainder from above and the live radius from below.  The periodic
calculation may therefore prove a single concrete local Taylor inequality on
each literal sheet/root geometry and feed it directly into the promoted
integrand; it may not replace the canonical selector by a fresh radius.

`P2NSRSPeriodicBudgetReduction` then makes the remaining periodic gate
literal. It evaluates every isolated stratum using the project's
zero-dimensional Hausdorff measure and proves

\[
  M_{\mathrm{root},n}(F,q)
  = G_q^{\mathrm{closed}}\bigl((n,1)\bigr).
\]

Consequently the whole periodic budget follows from exactly two finite
quantities: the one-dimensional sheet mass and the single series
`∑' n : ℤ, G_q^closed ((n,1))`. This is a reduction theorem, **not** a proof
that either quantity is finite. The next work must derive uniform explicit
Taylor/Cramer/Gram bounds for the live fields on those literal components and
then compare the resulting sequence with the established Gaussian packing
series. A legacy profile coefficient is not interchangeable with this live
series.

The first literal root-side inequality is now kernel-checked in
`P2NSRSPeriodicBudgetGeometry`: the Euclidean coordinate inequality gives

\[
 e^{-\|\operatorname{pairToPlane}(n,1)\|^2/2}
 \le e^{-n^2/2}.
\]

This supplies the correct Gaussian tail for the *actual* NSR-S prior factor.
It does not yet dominate `G_q`: the outstanding task is a uniform lower bound
for the live Cramer scale, together with uniform upper/lower control of the
canonical closed-grid Taylor fields on the fibre. The pivot implementation is
not a single-output-minor selector: it builds an orthonormal source normal
frame and its left inverse from the full output Gram matrix, so an apparent
`sin(πs)` coordinate zero is not by itself a scale singularity.

The coordinate issue behind that statement is now also closed at the literal
derivative level. `P2NSRSPositiveWitnessOwnership` bundles
`planeToPair` and `pairToPlane` as continuous linear maps, proves the true
Fréchet chain rule for the transported residual, and derives at every isolated
root the native Euclidean estimate

\[
  2^{-1/2}\lVert u\rVert
  \leq \lVert D F_{\mathrm{plane}}(z_n)u\rVert .
\]

It is obtained from the raw product-coordinate lower bound and the explicit
window `max-norm ≤ Euclidean-norm ≤ sqrt(2) max-norm`; no coordinate is called
an isometry.  This proves uniform full-rank geometry at the roots, but it is
deliberately **not** yet a bound for the selected Borel Cramer frame or for the
least closed-grid Taylor selector.  Those two live reductions remain the next
proof edge.

The formal result is stated at the actual `fderiv` as well: every transported
isolated root has an injective derivative.  Hence a future pivot-cardinality
or full-rank reduction must consume this theorem, not a duplicate coordinate
Jacobian.  What it still cannot do by itself is bound the entrywise mass of
the project’s selected Borel left inverse; that requires a finite-dimensional
operator-to-coordinate estimate for the chosen orthonormal frame.

The finite-dimensional consequence is now formal too: the same `fderiv` has
range `top` and its intrinsic normal space has dimension two at every isolated
root.  This is exactly the hypothesis needed to identify the live Borel pivot
as full-cardinality; it is not yet the stronger quantitative statement on the
selected pivot's inverse entries.

That cardinality reduction is now instantiated: the literal isolated root is
proved to lie in the `normalPivotCell` labelled by `Finset.univ`.  Thus the
future Cramer estimate has a single, actual full-pivot target at every root;
it need not split into a hidden family of coordinate-minor cases.

Finally, that pivot frame has been certified orthonormal and spanning on the
entire Euclidean plane at every isolated root.  `P2NSRSPeriodicPivotCramer`
now carries out the required finite-dimensional step for the **actual**
left-inverse expression.  For each output coordinate it selects a genuine
preimage under the literal `fderiv`, expands it in the selected Borel pivot
frame, and invokes the uniform lower derivative bound.  This gives, without
changing frames,

\[
 \bigl|L_{ik}(z_n)\bigr|\leq\sqrt2,
 \qquad
 \operatorname{entryMass}(L(z_n))\leq4\sqrt2,
 \qquad
 \sigma(z_n)\geq(1+4\sqrt2)^{-1}.
\]

Thus the Cramer factor in the live `G_q` has now been closed.  The remaining
root-side work was the canonical closed-grid Taylor selector and the
normal-Gram factor; the sheet integral remains a separate literal task.

### Taylor source certificate now explicit

`P2NSRSPeriodicTaylorCertificate` has also replaced the generic `C²`
existence placeholder on the raw isolated branches by the identity

\[
R_n(u,v)=\bigl((1+v)(-1)^n\sin(\pi u)-\pi(-1)^n u,\ v^2\bigr).
\]

Mathlib's global inequality
\( |t-\sin t|\le |t|^3/6 \), together with \(\pi\le4\), yields the
checked uniform product-norm estimate

\[
  \lVert R_n(u,v)\rVert_\infty\le16(u^2+v^2) \qquad (|u|\le1).
\]

This transport and selector step is now closed.  The same file proves the
Euclidean `Plane` estimate with its explicit `sqrt(2)` transport factor,
certifies the literal closed-grid index `64` at every root, and invokes the
existing least-selector theorems.  Consequently the actual canonical
remainder is at most `65` and its canonical window is at least `1/65`,
uniformly in the root index.

### Normal-Gram denominator now literal

`P2NSRSPeriodicNormalGram` closes the remaining root denominator without
identifying product and Euclidean norms.  It first computes the matrix of the
literal Fréchet derivative in the standard Euclidean orthonormal basis:

\[
 D F(z_n)=\operatorname{diag}\bigl(\pi(-1)^n,1\bigr).
\]

Mathlib's `LinearMap.normDet_eq_norm_det_toMatrix` then gives the **ambient**
normal-Gram factor exactly as \(\pi\).  A separate, reusable lemma proves
that whenever the derivative-defined normal space is `top`, its normal
restriction has the same `normDet`: it transports through the explicit
isometric equivalence from a top submodule rather than treating a subtype as
definitionally equal to the ambient plane.  The existing rank-selected
codomain-restriction lemma then transports this equality to the actual live
block.  Hence the literal skeleton denominator satisfies

\[
 J(z_n)=\pi \qquad (n\in\mathbb Z).
\]

The periodic root side of the promoted `G_q` therefore has all three live
non-Gaussian factors controlled: Cramer scale, canonical Taylor selector, and
normal Gram.  The next node combines them with the Gaussian tail directly;
the separate literal sheet integral remains untouched.

`P2NSRSPeriodicGaussianPacking` now closes the next, purely analytic leaf:

\[
 \sum_{n\in\mathbb Z} e^{-n^2/2}<\infty.
\]

It specializes Mathlib's theta-series Gaussian packing bound at temperature
`1/(2π)`.  More importantly, it supplies a kernel-checked domination bridge
whose premise is exactly

\[
G_q^{\mathrm{closed}}((n,1))\leq C e^{-n^2/2}.
\]

The bridge concludes the actual extended-nonnegative live root series is
finite.  It therefore does not conceal a profile coefficient, a root
enumeration weight, or a summable atlas.

### Root series now closed

`P2NSRSPeriodicRootEnvelope` performs the previously open product estimate
using only the live fields.  The Cramer lower bound is relaxed to
\(\sigma\ge 1/7\); the canonical remainder satisfies \(K+1\le66\); and
the literal radius definition has the necessary factor two.  Consequently it
proves

\[
r^{-1}\le924,
\qquad
\frac{K+1}{\sigma}\le462,
\qquad
\frac{K+1}{\sigma^2}\le3234.
\]

Together with \(J(z_n)=\pi\), the exact real integrand is bounded by

\[
G_q^{\mathrm{closed}}(z_n)
\le
\frac{1+924^q+462^q+3234^q}{\pi}
e^{-n^2/2}.
\]

The imported live-series bridge then proves
\(\sum_{n\in\mathbb Z}G_q^{\mathrm{closed}}(z_n)<\infty\) in Lean.  Thus
the entire periodic **root** gate is complete.  The only positive-instance
budget gate still open is the one-dimensional literal sheet integral.

### Remaining sheet gate: fixed proof order

The sheet cannot borrow the root proof: its normal rank is one, its normal
Gram varies with the sheet coordinate, and the required measure is literal
one-dimensional Hausdorff measure.  The next nodes therefore have the
following fixed dependency order.

1. **Closed source-normal subnode.**  The transported Fréchet derivative is
   now computed as \(\begin{psmallmatrix}0&\sin(\pi s)\\0&-1\end{psmallmatrix}\),
   its kernel is proved to be the horizontal tangent line, its
   derivative-defined normal space is proved to be the vertical line, and
   rank--nullity proves that the literal derivative range has dimension one.
   The literal derivative is also proved uniformly lower bounded by one on
   that true normal line, using the transported second Euclidean coordinate
   rather than a raw-product norm identification.
   The frozen selected range is additionally
   certified as the literal line spanned by \((\sin(\pi s),-1)\), providing
   the exact domain/codomain pair.  A direct \(\ell^2\) transport calculation
   gives the squared length \(1+\sin^2(\pi s)\) of the unit normal image.
   Crucially, `P2NSRSPeriodicSheetDerivative` now feeds the materialised
   one-element orthonormal basis of the **actual normal subtype** into
   Mathlib's `normDet_sq_eq_det_gram`; combined with positivity of the
   genuine normal restriction and the rank-selected isometric codomain
   transport, this proves
   \[
     J_{\mathrm{sheet}}(s)=\sqrt{1+\sin^2(\pi s)}\in[1,\sqrt2].
   \]
   Thus the denominator is a live restricted normal Gram, not a displayed
   ambient matrix surrogate.
   In particular this literal image norm is uniformly between \(1\) and
   \(\sqrt2\), with each inequality proved after the Euclidean transport.
   The source normal coordinate is now materialised as a named one-element
   orthonormal basis of the derivative-defined subtype; this keeps the next
   `normDet` calculation on the actual normal restriction rather than an
   ambient surrogate.
2. **Canonical Taylor selector closed.**
   `P2NSRSPeriodicSheetTaylor` derives the exact raw error
   \[
     \bigl(v[\sin(\pi(s+u))-\sin(\pi s)],\ v^2\bigr),
   \]
   uses the global sine Lipschitz inequality and \(\pi\le4\), and transports
   the result through the explicit Plane norm comparison.  It then certifies
   the same canonical closed-grid selector at index `16` for every real
   sheet coordinate: \(K_{\rm sheet}\le17\) and
   \(r_{\rm sheet}\ge1/17\).  This is a bound for the live least selector;
   it does not assume that a Borel selector is periodic.
3. **Actual Borel rank-one Cramer selector closed.**
   `P2NSRSPeriodicSheetPivotCramer` uses singleton reindexing only inside a
   live cell, so it never names the selected ambient coordinate.  It reduces
   the literal Gram determinant to (|w|^2), the project-defined
   adjugate-over-determinant row to (w_k/|w|^2), proves every row entry is
   bounded by one, and hence proves the complete Cramer entry mass is at
   most two.  Therefore the globally glued live scale obeys
   (sigma_{m sheet}ge 1/3).  The argument consumes the Borel frame,
   the true normal-space membership, and the literal derivative lower bound;
   it does not infer selector periodicity from residual periodicity.
4. Instantiate the project-normalized one-dimensional Hausdorff integral on
   the sheet from a named parametrisation, and dominate it by the ambient
   Gaussian after the preceding live factors have been bounded.  The
   pointwise portion is now closed in `P2NSRSPeriodicSheetEnvelope`:

   \[
     G_q(s,0)\le
       \bigl(1+108^q+54^q+162^q\bigr)e^{-s^2/2}.
   \]

   This is the literal closed-grid/Cramer field, rather than a profile proxy.
   The parameterization subnode is now also closed: the literal map
   `s ↦ pairToPlane(s,0)` is a proved isometry whose range is exactly the
   named sheet stratum.  Its project-normalized one-dimensional Hausdorff
   pushforward equals the restricted sheet measure.  Mathlib's scalar
   Gaussian integrability theorem therefore yields the finite sheet mass
   `periodicSheetIntrinsicGqMass q` for every `q`.

### Periodic positive instance: complete intrinsic budget

`P2NSRSPeriodicSheetHausdorffBudget` joins the exact sheet-mass theorem with
the already-closed literal root series.  The resulting theorem

\[
  \operatorname{HasClosedGridIntrinsicGqBudget}
  (q,\,F_{\mathrm{periodic}})
\]

is a finite sum of the **actual** project-normalized Hausdorff stratum
integrals.  It does not appeal to an atlas-summability premise, a profile
surrogate, or a generic nonlinear coarea axiom.  This closes the positive
witness gate for N2; it does not close the still-general N1 nonlinear
Hausdorff/coarea and N2 physical-allocation transfer.

This order follows the blueprint discipline: it isolates the genuinely new
rank-one/noncompact issue, preserves the literal fields, and prevents the
existing posterior rescaling proof from being misreported as a `G_q` budget
proof.

## External theorem boundary

The human proof may cite Federer's coarea formula only with its rectifiability,
measurability, and Jacobian hypotheses instantiated on each compact canonical
cell.  The standard formula is described by the [Encyclopedia of
Mathematics](https://encyclopediaofmath.org/wiki/Coarea_formula).  Mathlib's
[Hausdorff API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Hausdorff.html)
defines the relevant measure, while the checked project boundary currently
contains linear Hausdorff image formulas and square change-of-variables, not a
nonlinear coarea theorem.  No axiom is introduced for that gap.

## Falsification gate

Reject any proposed continuation that:

- adds a `Summable` cell sequence or an atlas field to `NSRSFibreSkeleton`;
- replaces Hausdorff stratum mass by ambient Lebesgue mass;
- treats the product calibration as a proof for arbitrary NSR-S geometry; or
- claims the budget from local `C²` regularity without a positive-instance
  proof.
