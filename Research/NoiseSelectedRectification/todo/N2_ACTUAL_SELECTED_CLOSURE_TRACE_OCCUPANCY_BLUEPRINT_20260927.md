# Generic N2 physical tangent occupancy / owner `G_q`: closure-trace atom

## Exact predecessor and target

`N2SelectedCellCurvedImageFubini20260926.selectedCell_likelihood_le_iterated_projectedGaussian`
puts the actual cell likelihood below an integral over its **curved product
image**, retaining the indicator `1_{C_n}(a,t)`.  The normal coordinate uses
the derivative at the selected base, so the tangent frames can vary with `n`.

`N2SelectedZeroSectionWeightedGqBudget20260926.tsum_selectedZeroCellGaussianArea_le_ownerGq_of_normalGram_bound`
charges the selected **zero-normal sections** to the same allocation's owner
`G_q`, under a uniform normal-Gram ceiling and common tangent dimension.  It
does not bound the off-zero sections of `C_n` appearing in the finite-noise
Fubini formula. The normal-Gram ceiling itself can be derived from an F-side
derivative bound by `N1N2FsideDerivativeWeightedZeroSectionTail20260926`.

The remaining proposed atom is a same-allocation inequality, uniformly in
small `epsilon`, of the form

```
epsilon^(-q) · Σ_{n≥N} ∫_{allocatedCell_n}
  exp(-‖F(z)-y‖²/(2 epsilon²)) prior(dz)
  ≤ Φ(N) + o_epsilon(1),       Φ(N) → 0,
```

where `Φ` is derived from the intrinsic owner `G_q` integral or a single
physical common-frame product bound. No separately assumed summable list of
cell coefficients is an acceptable producer. The inequality must retain
off-fibre tangent occupancy and the original selected physical cells. The
periodic nonlinear whole-tangent coefficient is already proved divergent in
`N2PeriodicWholeTangentChargeObstruction20260927.lean`; replacing the curved
indicator by the entire tangent space cannot prove this atom.

## Atomic F-side result proved here

The new Lean file
`N2SelectedCellClosureTraceOccupancy20260927.lean` proves, for each actual
selected cell `S_n` and every open `U` containing
`zeroFibre ∩ closure S_n`, that there exists `level_n(U)>0` with

```
S_n ∩ {z : ‖residual z‖ < level_n(U)} ⊆ U.
```

It also proves the exact finite-noise pointwise estimate on `S_n \ U`:

```
residualGaussianLikelihood data epsilon z
  ≤ exp(-level_n(U)^2/(2 epsilon^2))     (epsilon > 0).
```

Proof atoms: canonical cell lies in its finite source ball; its closure is
compact; F-side residual is continuous; the compact residual-gap lemma gives
a positive minimum outside `U`; the Gaussian comparison is monotonicity of
the exponential. This is a genuine F-side **fixed-cell** physical occupancy
result. It supplies exponential suppression for any fixed finite head after
integrating against a finite prior. It is only a necessary precursor to the
countable tail and does not establish the owner `G_q` bridge.

## Exact failure gate

The closed trace `zeroFibre ∩ closure S_n` need not equal the allocated zero
section `zeroFibre ∩ S_n`.  A simple Borel allocation model in `ℝ²` makes
this strict. Let `F(a,t)=a`, give the zero line `a=0, 0<t<1` to an earlier
cell, and let a later cell be `S=(0,1)×(0,1)`. Then the later allocated zero
section is empty and has zero weighted area, while its closure zero trace is
`{0}×[0,1]`. For every `epsilon>0`, the later cell has positive Gaussian
likelihood; in fact its likelihood divided by `epsilon` stays bounded away
from zero as `epsilon↓0` under any continuous prior density positive near
`(0,1/2)`. Thus a per-cell finite-noise bound by that cell's allocated
zero-section `G_q` charge, with no boundary-incidence term, is false for
general Borel disjointification. This model does **not** assert the opaque
canonical NSR-S selector realizes this exact rectangle; it is the failure
test for any proposed abstract area-to-occupancy lemma.

`N2BorelAllocatedBoundaryIncidenceCountermodel20260927.lean` checks the
set-level and positive-volume assertions: the earlier zero cell and later
cell are disjoint, the later allocated zero section is empty, the closure
zero trace contains `(0,1/2)`, and the later cell's Gaussian likelihood
lintegral against planar Lebesgue measure is strictly positive at every
positive noise scale. The stated `epsilon`-normalized lower bound is the
elementary further comparison on the fixed rectangle
`0<a<epsilon`, `1/4<t<3/4` for `epsilon<1`; it is not a Lean declaration in
this artifact.

For the actual selector, a successful next atom must either (i) prove a
quantitative boundary-incidence estimate from F and the allocation, charging
those lost zero-boundary strips once to owner `G_q`, or (ii) transport all
selected cells into one physical frame with a single integrable product
density. A fixed-cell threshold `level_n(U)` is insufficient because no
positive lower bound uniform over `n` has been derived, and the Gaussian
normalization magnifies precisely the scales where it may shrink.

## Check and status

From the repository root:

```
lake env lean Research/NoiseSelectedRectification/N2SelectedCellClosureTraceOccupancy20260927.lean
lake env lean Research/NoiseSelectedRectification/N2BorelAllocatedBoundaryIncidenceCountermodel20260927.lean
```

Both focused checks passed. All printed declarations use only `propext`,
`Classical.choice`, and `Quot.sound`; none has `sorryAx`. Status:
fixed-cell closure-trace occupancy **passed**; countable physical tangent
occupancy / owner `G_q` comparison **in progress**. This artifact does not
promote generic N2, the shortest-path claim, or the execution ledger.
