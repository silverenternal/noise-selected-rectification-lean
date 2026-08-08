# O2 periodic mixed-codimension witness

**Status: Lean-checked collapsed normal-rescaled posterior-law theorem for a
genuinely nonproper, countably variable-codimension fibre.  It proves
selection of the codimension-one sheet and a full bounded-Lipschitz law on
its normal-coordinate limit, but not a general coarea theorem.**

`P1PeriodicMixedCodimensionWitness.lean` studies the single smooth map

\[
 F(x,y)=\bigl(y\sin(\pi x),\;y(y-1)\bigr).
\]

The Lean theorem `periodicMixedForward_eq_zero_iff` proves its complete zero
fibre is

\[
 \{(s,0):s\in\mathbb R\}\;\cup\;\{(n,1):n\in\mathbb Z\}.
\]

Thus one map contains an unbounded rank-one sheet and a separated countable
family of rank-two isolated points. `periodicIsolatedPoint_injective` makes
the countability literal rather than an informal catalogue of branches.

## Certified local geometry

The module proves the actual Fréchet derivative

\[
 DF(x,y)=
 \begin{pmatrix}
 y\pi\cos(\pi x)&\sin(\pi x)\\
 0&2y-1
 \end{pmatrix}.
\]

On the sheet, its normal column is
`(sin(pi*s), -1)` and has Gram square
`sin(pi*s)^2 + 1 >= 1`.  The exact normal residual energy is

\[
 \lVert F(s,h)\rVert_2^2
 =h^2\bigl(\sin^2(\pi s)+(h-1)^2\bigr),
\]

with the certified half-window lower bound retaining the nonconstant Gram
coefficient.  At every `(n,1)`, the translated normal form is

\[
 F(n+u,1+v)=
 \bigl((1+v)(-1)^n\sin(\pi u),\;v(1+v)\bigr),
\]

and the derivative determinant is `pi * (-1)^n`, hence nonzero.  The standard
sine lower bound is used explicitly to prove, on
`|u| <= 1/4`, `|v| <= 1/2`,

\[
 u^2+v^2/4\le \lVert F(n+u,1+v)\rVert_2^2,
\]

uniformly in the integer branch.  This is a true codimension-two local
coercivity statement, not a supplied branch scale.

## Certified global physical allocation

`P1PeriodicMixedCodimensionPhysicalAllocation.lean` now derives a physical
countable allocation from the same residual geometry.  It assigns the sheet
the closed strip

\[
 \mathbb R\times[-1/2,1/2],
\]

and the `n`-th isolated point the open box

\[
 (n-1/4,n+1/4)\times(1/2,3/2).
\]

The second family is already isolated-minus-sheet by its strict vertical
lower bound; distinct boxes are disjoint by integer spacing.  Lean proves
measurability, the resulting `Nat`-indexed physical allocation, and the
literal cemetery equality.

The key global argument uses the floor-selected nearest integer
`n = floor(x+1/2)` and the elementary estimate

\[
 2|x-n|\le |\sin(\pi x)| \qquad (|x-n|\le 1/2).
\]

From the actual two-coordinate energy, it proves

\[
 \lVert F(x,y)\rVert_2^2\le 1/16
 \quad\Longrightarrow\quad
 (x,y)\text{ belongs to one allocated cell}.
\]

Consequently the literal allocation cemetery has the verified energy gap
\(\lVert F\rVert_2^2\ge1/16\).  This is a global nonproper/countable
geometry result; neither the cover nor the gap is a field assumed by an
abstract posterior theorem.

## Certified Gaussian evidence and cemetery tail

`P1PeriodicMixedCodimensionGaussianTail.lean` uses the actual ambient prior

\[
 p(x,y)=\exp\bigl(-(x^2+y^2)/2\bigr)
\]

and the actual finite-noise likelihood
\(\exp(-\lVert F(x,y)\rVert^2/(2\epsilon^2))\).  On the fixed tangential
sheet box `[-1/2,1/2] x [-epsilon,epsilon]`, it proves the literal density
lower bound `exp(-15/8)`.  Thus the globally normalized evidence obeys

\[
  Z_\epsilon\ge 2\epsilon\,e^{-15/8}\qquad(0<\epsilon\le1/2).
\]

The physical-allocation cemetery has energy at least `1/16`, hence likelihood
at most \(\exp(-1/(32\epsilon^2))\).  Since the Gaussian prior is proved
integrable in Lean, the module derives both

\[
 \epsilon^{-1}\!\int_{\mathrm{cemetery}}pL_\epsilon\to0
 \quad\text{and}\quad
 \int_{\mathrm{cemetery}}\frac{pL_\epsilon}{Z_\epsilon}\to0.
\]

These bounds are for the real posterior, not proxy coefficients.

The same module also proves that the allocation's literal enumeration has
proper squared depth

\[
 i/2-1\le |\operatorname{periodicIsolatedIndex}(i)|^2,
\]

and therefore the branch-position amplitude
\(\exp(-|n_i|^2/4)\) is summable.  This is a derived fact about the actual
integer allocation, not a `Summable` field passed to a general theorem.
Moreover, the literal horizontal box radius gives the pointwise domination

\[
 p(x,y)\le e^{1/32}\exp(-|n_i|^2/4)
\]

on the `i`-th isolated box, and the same bound holds for the finite-noise
posterior density because its likelihood is at most one.  This genuinely
ties the derived series to the physical allocation, while retaining the
noise factor required for the next calculation.

## Certified countable selection

`P1PeriodicMixedCodimensionGaussianTail.lean` now carries the literal
physical isolated boxes through a unit-Jacobian coordinate change and proves
the countable, rather than branchwise, estimate

\[
 \int_{\bigcup_i B_i}pL_\epsilon\le
 4\pi e^{1/32}\epsilon^2
 \sum_i e^{-\lvert n_i\rvert^2/4}.
\]

After division by the real sheet evidence floor, the normalized mass of the
whole codimension-two union is `O(epsilon)` and tends to zero.  This is
recorded by
`periodicPosteriorDensity_iUnion_isolatedTubes_mass_le` and
`periodicPosteriorWeight_iUnion_isolatedTubes_mass_tendsto_zero`; the
summable factor is derived from the actual `Int`-to-`Nat` allocation, not
passed as a premise.

`P1PeriodicMixedCodimensionSelection.lean` then proves a positive energy
barrier on every fixed sheet-normal band and combines it with the literal
isolated union and cemetery allocation.  Its final theorem,
`periodicPosteriorWeight_sheetNormalTube_compl_mass_tendsto_zero`, states
that for every fixed `delta > 0`, the *complete normalized posterior* gives
vanishing mass to `|y| > delta`.  Thus the noncompact codimension-one sheet
is genuinely selected over every countable codimension-two branch in this
one nonlinear posterior model.

## Certified full normal-coordinate posterior law

`P1PeriodicMixedCodimensionRescaledSheet.lean` makes the physical map
`(s,u) ↦ (s, epsilon*u)` explicit, retains its determinant `epsilon`, and
uses the exact residual identity

\[
 \lVert F(s,\epsilon u)\rVert^2
 =\epsilon^2u^2\bigl(\sin^2(\pi s)+(\epsilon u-1)^2\bigr).
\]

The rescaled density is dominated by the derived integrable envelope
`exp(-s^2/2) exp(-u^2/8)` and converges by DCT to

\[
 e^{-s^2/2}
 e^{-u^2(\sin^2(\pi s)+1)/2}.
\]

The proof separately shows that the entire physical complement is
`o(epsilon)` before normalization: the countable isolated union supplies the
real `O(epsilon^2)` term and the cemetery supplies the exponentially small
term.  It therefore derives the true evidence asymptotic rather than
normalizing a selected-sheet proxy.

Finally, `P1PeriodicMixedCodimensionFullRescaledLaw.lean` constructs the
finite laws as pushforwards of the **actual normalized ambient posterior**:
on the sheet it records `(s,y/epsilon)`, and off the sheet it records one
fixed cemetery point.  The theorem
`periodicCollapsedRescaledSheetMeasure_boundedLipschitzConverges` proves
bounded-Lipschitz convergence to the named probability measure with the
displayed nonconstant Gram factor.  Thus both the countably many
codimension-two boxes and the exterior are present in the finite laws and
proved negligible, not discarded by definition.

`P1PeriodicMixedCodimensionAmbientLaw.lean` closes the separate
epsilon-dependent de-rescaling step.  Rather than invoking a fixed-map
continuous-mapping theorem for the moving map `(s,u) ↦ (s,epsilon*u)`, it
uses pointwise continuity of every bounded ambient test and the same
integrable normal-coordinate envelope.  Its theorem
`periodicPosteriorMeasure_boundedLipschitzConverges_periodicAmbientLimit`
therefore gives the **original ambient posterior** bounded-Lipschitz limit:
the named limit measure is supported on `y = 0` with the correctly derived
`periodicGaussianPrior(s,0) / sqrt(sin(pi*s)^2+1)` tangential coefficient.

## Publication theorem package

`P1PeriodicMixedCodimensionPublicationTheorem.lean` is now the stable
Lean-certified citation point for this witness.  Its positive theorem package
bundles the exact zero-fibre catalogue, sheet-selection limit, collapsed
normal-rescaled bounded-Lipschitz law, ambient bounded-Lipschitz law, and the
probability-measure status of the finite and limiting laws.  The same module
also exposes the escaping posterior non-tightness theorem as the sharpness
package for the P1 route.

This package is deliberately witness-level.  It proves that the phenomenon is
real for one smooth nonproper, variable-codimension nonlinear model; it does
not instantiate the arbitrary clean-fibre `G_q` theorem.

## Deliberate boundary

This completes a hard explicit variable-codimension, nonproper witness,
both in normal-rescaled and original ambient form; it does **not** construct
the measurable nonlinear clean-fibre atlas, smooth
normal frames, Hausdorff/coarea disintegration, trace/incidence estimates, or
single intrinsic `G_q` field required by arbitrary P1.  The valid
epsilon-dependent de-rescaling here is an explicit witness proof, not a
license to promote arbitrary rescaled laws by a fixed-map argument.
